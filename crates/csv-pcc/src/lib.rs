//! `csv-pcc`: Proof-Carrying Covenants (PCC) and Lean 4 kernel verification
//! for `bitcoin-csv-lean` (zero Plonky3, zero `cmyk-vm`).
//!
//! Verifies `lean4export` NDJSON covenant certificates in-process via `nanoda_lib`
//! and provides a Lean-native public CSV epoch/spend backend implementing `csv_core` traits.

use std::collections::BTreeSet;
use std::io::Read;
use std::sync::{Arc, OnceLock};

use csv_core::{
    compute_mint_sighash32, compute_reg_sighash32, verify_issuer_sig, AssetRegRecord, Digest32,
    EpochVerifier, MintRecord, SpendProver, SpendStatement, SpendVerifier, ZERO_DIGEST32,
};
use thiserror::Error;

pub const SPEND_VM_SLOTS: usize = 32;
pub const FIELD_LIMB_BOUND: u32 = 0x7f00_0001;

const MAX_KERNEL_EXPORT_GZIP_BYTES: usize = 1_000_000;
const MAX_KERNEL_EXPORT_RAW_BYTES: u64 = 6_000_000;
const PAYOUT_EXPORT_DIGEST: [u8; 32] = [
    0xe4, 0x2d, 0x02, 0x2d, 0x83, 0x36, 0x87, 0x85, 0x91, 0x97, 0x7b, 0x99, 0x74, 0x66, 0x9d, 0xa3,
    0xfa, 0xdd, 0xa2, 0x72, 0xad, 0xe3, 0x76, 0xe1, 0x03, 0xc8, 0xf2, 0xe8, 0x24, 0xa4, 0x1f, 0x8a,
];
const STATE_EXPORT_DIGEST: [u8; 32] = [
    0xf3, 0x84, 0xe5, 0x2d, 0x52, 0x4b, 0x4a, 0x79, 0x9d, 0xcd, 0x55, 0x2a, 0xc0, 0x3a, 0xde, 0x74,
    0x5f, 0xd4, 0x5c, 0xd6, 0xe6, 0x30, 0xd4, 0xed, 0xec, 0xd1, 0x46, 0xdc, 0x5b, 0x08, 0x0b, 0x3a,
];

static PAYOUT_KERNEL_CHECK: OnceLock<Result<(), String>> = OnceLock::new();
static STATE_KERNEL_CHECK: OnceLock<Result<(), String>> = OnceLock::new();

#[derive(Error, Debug, Clone, PartialEq, Eq)]
pub enum PccError {
    #[error("covenant certificate error: {0}")]
    CovenantCert(String),
    #[error("public CSV error: {0}")]
    PublicCsv(String),
}

/// Covenant instruction op matching `Cmyk.CovenantCert.SpendVmOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CovenantOp {
    Nop,
    Ldi { dst: usize, imm: u32 },
    LdCtx { dst: usize, slot: usize },
    Add { dst: usize, a: usize, b: usize },
    Sub { dst: usize, a: usize, b: usize },
    Mul { dst: usize, a: usize, b: usize },
    Eq { dst: usize, a: usize, b: usize },
    IsZero { dst: usize, a: usize },
    Assert { a: usize },
}

/// Canonical `(op_word, imm)` encoding matching `Cmyk.CovenantCert.encodeOp`.
pub fn encode_covenant_op_u32(op: CovenantOp) -> (u32, u32) {
    let (tag, dst, a, b, imm) = match op {
        CovenantOp::Nop => (0u32, 0usize, 0usize, 0usize, 0u32),
        CovenantOp::Ldi { dst, imm } => (1, dst, 0, 0, imm),
        CovenantOp::LdCtx { dst, slot } => (2, dst, 0, 0, slot as u32),
        CovenantOp::Add { dst, a, b } => (3, dst, a, b, 0),
        CovenantOp::Sub { dst, a, b } => (4, dst, a, b, 0),
        CovenantOp::Mul { dst, a, b } => (5, dst, a, b, 0),
        CovenantOp::Eq { dst, a, b } => (6, dst, a, b, 0),
        CovenantOp::IsZero { dst, a } => (7, dst, a, 0, 0),
        CovenantOp::Assert { a } => (8, 0, a, 0, 0),
    };
    let word = tag * 512 + (dst as u32) * 64 + (a as u32) * 8 + (b as u32);
    (word, imm)
}

/// Computes the canonical 32-byte BLAKE2b covenant `contract_id` over `ops`.
pub fn compute_covenant_id(ops: &[CovenantOp]) -> Digest32 {
    let mut state = blake2b_simd::Params::new()
        .hash_length(32)
        .personal(b"csv-pcc-cid-v1\0\0")
        .to_state();
    state.update(&(ops.len() as u32).to_le_bytes());
    for &op in ops {
        let (w, imm) = encode_covenant_op_u32(op);
        state.update(&w.to_le_bytes());
        state.update(&imm.to_le_bytes());
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(state.finalize().as_bytes());
    out
}

/// Explicit wallet trust classification for a stored coin's covenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CovenantTrust {
    Plain,
    UncertifiedCovenant,
    CertifiedCovenant(CovenantPolicySpec),
}

/// Wallet-understood covenant safety policy matching `Cmyk.CovenantCert.CovenantPolicy`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CovenantPolicySpec {
    ExactOut0(u64),
    EpochExact(u64),
    OwnerLimb0Lock(u32),
    StateLimb0Guard(u32),
    Both(Box<CovenantPolicySpec>, Box<CovenantPolicySpec>),
}

fn payout64_owner_ops(expected_out0: u64, expected_owner_limb0: u32) -> Vec<CovenantOp> {
    let mut ops = Vec::with_capacity(18);
    for limb in 0..4 {
        let limb_val = ((expected_out0 >> (limb * 16)) & 0xFFFF) as u32;
        ops.push(CovenantOp::LdCtx {
            dst: 0,
            slot: 24 + limb,
        });
        ops.push(CovenantOp::Ldi {
            dst: 1,
            imm: limb_val,
        });
        ops.push(CovenantOp::Eq {
            dst: 2,
            a: 0,
            b: 1,
        });
        ops.push(CovenantOp::Assert { a: 2 });
    }
    ops.push(CovenantOp::LdCtx { dst: 0, slot: 32 });
    ops.push(CovenantOp::Ldi {
        dst: 1,
        imm: expected_owner_limb0,
    });
    ops.push(CovenantOp::Eq {
        dst: 2,
        a: 0,
        b: 1,
    });
    ops.push(CovenantOp::Assert { a: 2 });
    ops
}

fn state_limb0_ops(required_state_limb0: u32) -> Vec<CovenantOp> {
    vec![
        CovenantOp::LdCtx { dst: 0, slot: 52 },
        CovenantOp::Ldi {
            dst: 1,
            imm: required_state_limb0,
        },
        CovenantOp::Eq {
            dst: 2,
            a: 0,
            b: 1,
        },
        CovenantOp::Assert { a: 2 },
    ]
}

/// Proof-Carrying Covenant certificate pairing policy ops with a gzipped `lean4export` proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CovenantCertificate {
    pub ops: Vec<CovenantOp>,
    pub policy: CovenantPolicySpec,
    pub kernel_export_gzip: Option<Arc<[u8]>>,
}

impl CovenantCertificate {
    pub fn to_wire(&self) -> Result<Vec<u8>, PccError> {
        let mut out = Vec::new();
        out.push(1);
        match &self.policy {
            CovenantPolicySpec::Both(a, b) => {
                if let (
                    CovenantPolicySpec::ExactOut0(value),
                    CovenantPolicySpec::OwnerLimb0Lock(owner),
                ) = (&**a, &**b)
                {
                    out.push(1);
                    out.extend_from_slice(&value.to_le_bytes());
                    out.extend_from_slice(&owner.to_le_bytes());
                } else {
                    return Err(PccError::CovenantCert("unsupported policy".into()));
                }
            }
            CovenantPolicySpec::StateLimb0Guard(state) => {
                out.push(2);
                out.extend_from_slice(&state.to_le_bytes());
            }
            _ => return Err(PccError::CovenantCert("unsupported policy".into())),
        }
        let gzip = self
            .kernel_export_gzip
            .as_ref()
            .ok_or_else(|| PccError::CovenantCert("missing kernel export".into()))?;
        if gzip.len() > MAX_KERNEL_EXPORT_GZIP_BYTES {
            return Err(PccError::CovenantCert(
                "kernel export exceeds compressed size limit".into(),
            ));
        }
        out.extend_from_slice(&(gzip.len() as u32).to_le_bytes());
        out.extend_from_slice(gzip);
        Ok(out)
    }

    pub fn to_wire_ref(&self) -> Result<Vec<u8>, PccError> {
        let mut out = Vec::new();
        out.push(2);
        match &self.policy {
            CovenantPolicySpec::Both(a, b) => {
                if let (
                    CovenantPolicySpec::ExactOut0(value),
                    CovenantPolicySpec::OwnerLimb0Lock(owner),
                ) = (&**a, &**b)
                {
                    out.push(1);
                    out.extend_from_slice(&value.to_le_bytes());
                    out.extend_from_slice(&owner.to_le_bytes());
                    out.extend_from_slice(&PAYOUT_EXPORT_DIGEST);
                } else {
                    return Err(PccError::CovenantCert("unsupported policy".into()));
                }
            }
            CovenantPolicySpec::StateLimb0Guard(state) => {
                out.push(2);
                out.extend_from_slice(&state.to_le_bytes());
                out.extend_from_slice(&STATE_EXPORT_DIGEST);
            }
            _ => return Err(PccError::CovenantCert("unsupported policy".into())),
        }
        Ok(out)
    }

    pub fn from_wire(bytes: &[u8]) -> Result<Self, PccError> {
        if bytes.len() >= 2 && bytes[0] == 2 {
            let (cert, digest) = match bytes[1] {
                1 if bytes.len() == 46 => {
                    let value = u64::from_le_bytes(bytes[2..10].try_into().unwrap());
                    let owner = u32::from_le_bytes(bytes[10..14].try_into().unwrap());
                    (
                        Self::payout64_owner_limb0_lock(value, owner),
                        PAYOUT_EXPORT_DIGEST,
                    )
                }
                2 if bytes.len() == 38 => {
                    let state = u32::from_le_bytes(bytes[2..6].try_into().unwrap());
                    (Self::state_limb0_guard(state), STATE_EXPORT_DIGEST)
                }
                _ => {
                    return Err(PccError::CovenantCert(
                        "invalid covenant reference tag or length".into(),
                    ))
                }
            };
            if bytes[bytes.len() - 32..] != digest {
                return Err(PccError::CovenantCert(
                    "unsupported covenant export reference".into(),
                ));
            }
            return Ok(cert);
        }
        if bytes.len() < 10 || bytes[0] != 1 {
            return Err(PccError::CovenantCert(
                "invalid covenant wire version or length".into(),
            ));
        }
        let (mut cert, offset) = match bytes[1] {
            1 if bytes.len() >= 18 => {
                let value = u64::from_le_bytes(bytes[2..10].try_into().unwrap());
                let owner = u32::from_le_bytes(bytes[10..14].try_into().unwrap());
                (Self::payout64_owner_limb0_lock(value, owner), 14)
            }
            2 if bytes.len() >= 10 => {
                let state = u32::from_le_bytes(bytes[2..6].try_into().unwrap());
                (Self::state_limb0_guard(state), 6)
            }
            _ => {
                return Err(PccError::CovenantCert(
                    "invalid covenant template tag or length".into(),
                ))
            }
        };
        let len = u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap()) as usize;
        if len > MAX_KERNEL_EXPORT_GZIP_BYTES || bytes.len() != offset + 4 + len {
            return Err(PccError::CovenantCert("invalid covenant export length".into()));
        }
        cert.kernel_export_gzip = Some(Arc::from(&bytes[offset + 4..]));
        Ok(cert)
    }

    pub fn payout64_owner_limb0_lock(expected_out0: u64, expected_owner_limb0: u32) -> Self {
        Self {
            ops: payout64_owner_ops(expected_out0, expected_owner_limb0),
            policy: CovenantPolicySpec::Both(
                Box::new(CovenantPolicySpec::ExactOut0(expected_out0)),
                Box::new(CovenantPolicySpec::OwnerLimb0Lock(expected_owner_limb0)),
            ),
            kernel_export_gzip: Some(Arc::from(
                &include_bytes!("../../../formal/certs/payout64-owner-limb0.ndjson.gz")[..],
            )),
        }
    }

    pub fn state_limb0_guard(required_state_limb0: u32) -> Self {
        Self {
            ops: state_limb0_ops(required_state_limb0),
            policy: CovenantPolicySpec::StateLimb0Guard(required_state_limb0),
            kernel_export_gzip: Some(Arc::from(
                &include_bytes!("../../../formal/certs/state-limb0-guard.ndjson.gz")[..],
            )),
        }
    }

    pub fn contract_id(&self) -> Digest32 {
        compute_covenant_id(&self.ops)
    }
}

pub trait CovenantCertVerifier {
    fn verify(
        &self,
        cert: &CovenantCertificate,
        expected_contract_id: &Digest32,
    ) -> Result<(), PccError>;
}

fn check_contract_binding(
    cert: &CovenantCertificate,
    expected_contract_id: &Digest32,
) -> Result<(), PccError> {
    if *expected_contract_id == ZERO_DIGEST32 {
        return Err(PccError::CovenantCert(
            "cannot attach covenant certificate to a plain note (zero contract_id)".into(),
        ));
    }
    if cert.ops.is_empty() || cert.ops.len() > SPEND_VM_SLOTS {
        return Err(PccError::CovenantCert(
            "covenant ops length must be in 1..=32".into(),
        ));
    }
    if &compute_covenant_id(&cert.ops) != expected_contract_id {
        return Err(PccError::CovenantCert(
            "covenant ops do not hash to contract_id".into(),
        ));
    }
    Ok(())
}

#[cfg(panic = "abort")]
fn check_export_with_nanoda(_: &[u8], _: &str) -> Result<(), String> {
    Err("in-process Lean kernel requires panic=unwind; abort profile is unsupported".into())
}

#[cfg(panic = "unwind")]
fn check_export_with_nanoda(gzip: &[u8], theorem: &str) -> Result<(), String> {
    if gzip.len() > MAX_KERNEL_EXPORT_GZIP_BYTES {
        return Err("kernel export exceeds compressed size limit".into());
    }
    let mut raw = Vec::new();
    flate2::read::GzDecoder::new(gzip)
        .take(MAX_KERNEL_EXPORT_RAW_BYTES + 1)
        .read_to_end(&mut raw)
        .map_err(|e| format!("decompress kernel export: {e}"))?;
    if raw.len() as u64 > MAX_KERNEL_EXPORT_RAW_BYTES {
        return Err("kernel export exceeds raw size limit".into());
    }
    let config: nanoda_lib::util::Config = serde_json::from_value(serde_json::json!({
        "use_stdin": true,
        "num_threads": 1,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": true,
        "nat_extension": true,
        "string_extension": true,
        "pp_declars": [theorem],
        "unknown_pp_declar_hard_error": true,
        "print_axioms": false
    }))
    .map_err(|e| format!("configure Rust Lean kernel: {e}"))?;
    let checked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (export, _) = nanoda_lib::parser::parse_export_file(
            std::io::BufReader::new(std::io::Cursor::new(raw)),
            config,
        )
        .map_err(|e| format!("parse Lean kernel export: {e}"))?;
        export.check_all_declars();
        Ok::<(), String>(())
    }));
    checked.map_err(|_| "Rust Lean kernel rejected exported proof".to_string())?
}

/// Checks covenant templates in-process using exported Lean 4 declarations and `nanoda_lib`.
#[derive(Clone, Copy, Debug, Default)]
pub struct ExportedKernelCertVerifier;

impl CovenantCertVerifier for ExportedKernelCertVerifier {
    fn verify(
        &self,
        cert: &CovenantCertificate,
        expected_contract_id: &Digest32,
    ) -> Result<(), PccError> {
        check_contract_binding(cert, expected_contract_id)?;
        let (expected_digest, theorem, cache) = match &cert.policy {
            CovenantPolicySpec::Both(a, b) => {
                if let (
                    CovenantPolicySpec::ExactOut0(value),
                    CovenantPolicySpec::OwnerLimb0Lock(owner),
                ) = (&**a, &**b)
                {
                    if *owner >= FIELD_LIMB_BOUND
                        || cert.ops != payout64_owner_ops(*value, *owner)
                    {
                        return Err(PccError::CovenantCert(
                            "payout template ops or owner limb mismatch".into(),
                        ));
                    }
                    (
                        PAYOUT_EXPORT_DIGEST,
                        "Cmyk.CovenantCert.payout64OwnerLimb0Prog_satisfies",
                        &PAYOUT_KERNEL_CHECK,
                    )
                } else {
                    return Err(PccError::CovenantCert(
                        "unsupported exported covenant policy".into(),
                    ));
                }
            }
            CovenantPolicySpec::StateLimb0Guard(state) => {
                if *state >= FIELD_LIMB_BOUND || cert.ops != state_limb0_ops(*state) {
                    return Err(PccError::CovenantCert(
                        "state template ops or limb mismatch".into(),
                    ));
                }
                (
                    STATE_EXPORT_DIGEST,
                    "Cmyk.CovenantCert.stateLimb0GuardProg_satisfies",
                    &STATE_KERNEL_CHECK,
                )
            }
            _ => {
                return Err(PccError::CovenantCert(
                    "unsupported exported covenant policy".into(),
                ))
            }
        };
        let gzip = cert.kernel_export_gzip.as_ref().ok_or_else(|| {
            PccError::CovenantCert("missing exported Lean kernel certificate".into())
        })?;
        let digest = blake2b_simd::Params::new().hash_length(32).hash(gzip);
        if digest.as_bytes() != expected_digest {
            return Err(PccError::CovenantCert(
                "exported Lean certificate digest mismatch".into(),
            ));
        }
        cache
            .get_or_init(|| check_export_with_nanoda(gzip, theorem))
            .clone()
            .map_err(PccError::CovenantCert)
    }
}

/// Public (non-ZK) Lean CSV spend proof: exposes the input/output values and optional PCC cert
/// so any verifier can check value conservation, commitment openings, and Lean PCC directly.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicLeanSpendProof {
    pub asset: Digest32,
    pub in_value: u64,
    pub in_owner: Digest32,
    pub in_rho: Digest32,
    pub out0_value: u64,
    pub out0_owner: Digest32,
    pub out0_rho: Digest32,
    pub out1_value: u64,
    pub out1_owner: Digest32,
    pub out1_rho: Digest32,
    pub covenant_wire: Option<Vec<u8>>,
}

/// Witness for [`PublicLeanBackend`].
#[derive(Clone, Debug)]
pub struct PublicLeanWitness {
    pub epoch: u64,
    pub epoch_root: Digest32,
    pub prev_chain_head: Digest32,
    pub asset: Digest32,
    pub in_value: u64,
    pub in_owner: Digest32,
    pub in_rho: Digest32,
    pub out0_value: u64,
    pub out0_owner: Digest32,
    pub out0_rho: Digest32,
    pub out1_value: u64,
    pub out1_owner: Digest32,
    pub out1_rho: Digest32,
    pub fee: u64,
    pub covenant: Option<CovenantCertificate>,
    pub ctx_hash: Digest32,
}

/// Computes canonical BLAKE2b-256 note commitment for `bitcoin-csv-lean`.
pub fn compute_note_cm32(
    asset: &Digest32,
    value: u64,
    owner: &Digest32,
    rho: &Digest32,
    contract_id: &Digest32,
) -> Digest32 {
    let mut s = blake2b_simd::Params::new()
        .hash_length(32)
        .personal(b"csv-lean-note-1\0")
        .to_state();
    s.update(asset);
    s.update(&value.to_le_bytes());
    s.update(owner);
    s.update(rho);
    s.update(contract_id);
    let mut out = [0u8; 32];
    out.copy_from_slice(s.finalize().as_bytes());
    out
}

/// Computes canonical BLAKE2b-256 nullifier for `bitcoin-csv-lean`.
pub fn compute_nullifier32(owner: &Digest32, rho: &Digest32) -> Digest32 {
    let mut s = blake2b_simd::Params::new()
        .hash_length(32)
        .personal(b"csv-lean-nf-v1\0\0")
        .to_state();
    s.update(owner);
    s.update(rho);
    let mut out = [0u8; 32];
    out.copy_from_slice(s.finalize().as_bytes());
    out
}

/// Lean-native public CSV spend backend (zero ZK, Lean `nanoda_lib` PCC).
#[derive(Clone, Copy, Debug, Default)]
pub struct PublicLeanBackend;

impl SpendProver for PublicLeanBackend {
    type Witness = PublicLeanWitness;
    type Proof = PublicLeanSpendProof;

    fn prove_spend(
        &self,
        w: &Self::Witness,
    ) -> Result<(Self::Proof, SpendStatement), csv_core::Error> {
        let out_sum = w
            .out0_value
            .checked_add(w.out1_value)
            .and_then(|s| s.checked_add(w.fee))
            .ok_or_else(|| csv_core::Error::InvalidInput("output sum overflow".into()))?;
        if out_sum != w.in_value {
            return Err(csv_core::Error::InvalidInput(
                "value conservation failed".into(),
            ));
        }
        let (contract_id, covenant_wire) = match &w.covenant {
            Some(cert) => (
                cert.contract_id(),
                Some(
                    cert.to_wire_ref()
                        .map_err(|e| csv_core::Error::InvalidInput(e.to_string()))?,
                ),
            ),
            None => (ZERO_DIGEST32, None),
        };
        let in_note_cm =
            compute_note_cm32(&w.asset, w.in_value, &w.in_owner, &w.in_rho, &contract_id);
        let out0_cm =
            compute_note_cm32(&w.asset, w.out0_value, &w.out0_owner, &w.out0_rho, &ZERO_DIGEST32);
        let out1_cm =
            compute_note_cm32(&w.asset, w.out1_value, &w.out1_owner, &w.out1_rho, &ZERO_DIGEST32);
        let nullifier = compute_nullifier32(&w.in_owner, &w.in_rho);

        let proof = PublicLeanSpendProof {
            asset: w.asset,
            in_value: w.in_value,
            in_owner: w.in_owner,
            in_rho: w.in_rho,
            out0_value: w.out0_value,
            out0_owner: w.out0_owner,
            out0_rho: w.out0_rho,
            out1_value: w.out1_value,
            out1_owner: w.out1_owner,
            out1_rho: w.out1_rho,
            covenant_wire,
        };
        let stmt = SpendStatement {
            epoch: w.epoch,
            epoch_root: w.epoch_root,
            prev_chain_head: w.prev_chain_head,
            in_note_cm,
            out0_cm,
            out1_cm,
            nullifier,
            fee: w.fee,
            contract_id,
            ctx_hash: w.ctx_hash,
        };
        Ok((proof, stmt))
    }
}

impl SpendVerifier for PublicLeanBackend {
    type Proof = PublicLeanSpendProof;

    fn verify_spend(
        &self,
        proof: &Self::Proof,
        public: &SpendStatement,
    ) -> Result<(), csv_core::Error> {
        let out_sum = proof
            .out0_value
            .checked_add(proof.out1_value)
            .and_then(|s| s.checked_add(public.fee))
            .ok_or_else(|| csv_core::Error::InvalidInput("output sum overflow".into()))?;
        if out_sum != proof.in_value {
            return Err(csv_core::Error::InvalidInput(
                "value conservation failed".into(),
            ));
        }
        if public.contract_id != ZERO_DIGEST32 {
            let wire = proof.covenant_wire.as_ref().ok_or_else(|| {
                csv_core::Error::InvalidInput("missing PCC covenant wire".into())
            })?;
            let cert = CovenantCertificate::from_wire(wire)
                .map_err(|e| csv_core::Error::InvalidInput(e.to_string()))?;
            ExportedKernelCertVerifier
                .verify(&cert, &public.contract_id)
                .map_err(|e| csv_core::Error::InvalidInput(e.to_string()))?;
        }
        let expected_in = compute_note_cm32(
            &proof.asset,
            proof.in_value,
            &proof.in_owner,
            &proof.in_rho,
            &public.contract_id,
        );
        let expected_out0 = compute_note_cm32(
            &proof.asset,
            proof.out0_value,
            &proof.out0_owner,
            &proof.out0_rho,
            &ZERO_DIGEST32,
        );
        let expected_out1 = compute_note_cm32(
            &proof.asset,
            proof.out1_value,
            &proof.out1_owner,
            &proof.out1_rho,
            &ZERO_DIGEST32,
        );
        let expected_nf = compute_nullifier32(&proof.in_owner, &proof.in_rho);
        if expected_in != public.in_note_cm
            || expected_out0 != public.out0_cm
            || expected_out1 != public.out1_cm
            || expected_nf != public.nullifier
        {
            return Err(csv_core::Error::InvalidInput(
                "public CSV commitment/nullifier mismatch".into(),
            ));
        }
        Ok(())
    }
}

/// Minimal sealed epoch for `bitcoin-csv-lean` (public Lean + SLH-DSA issuance + nullifiers).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedLeanEpoch {
    pub epoch: u64,
    pub prev_chain_head: Digest32,
    pub chain_head: Digest32,
    pub registrations: Vec<AssetRegRecord>,
    pub mints: Vec<MintRecord>,
    pub nullifiers: Vec<Digest32>,
}

impl SealedLeanEpoch {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"CSVLN1");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.prev_chain_head);
        out.extend_from_slice(&self.chain_head);
        out.extend_from_slice(&(self.registrations.len() as u32).to_le_bytes());
        for r in &self.registrations {
            out.extend_from_slice(&r.asset);
            out.extend_from_slice(&r.issuer_pk);
            out.extend_from_slice(&r.cap.to_le_bytes());
            out.extend_from_slice(&(r.issuer_sig.len() as u32).to_le_bytes());
            out.extend_from_slice(&r.issuer_sig);
        }
        out.extend_from_slice(&(self.mints.len() as u32).to_le_bytes());
        for m in &self.mints {
            out.extend_from_slice(&m.asset);
            out.extend_from_slice(&m.issuer_pk);
            out.extend_from_slice(&m.note_cm);
            out.extend_from_slice(&m.before.to_le_bytes());
            out.extend_from_slice(&m.after.to_le_bytes());
            out.extend_from_slice(&m.cap.to_le_bytes());
            out.extend_from_slice(&(m.issuer_sig.len() as u32).to_le_bytes());
            out.extend_from_slice(&m.issuer_sig);
        }
        out.extend_from_slice(&(self.nullifiers.len() as u32).to_le_bytes());
        for nf in &self.nullifiers {
            out.extend_from_slice(nf);
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, csv_core::Error> {
        if bytes.len() < 6 + 8 + 32 + 32 + 12 || &bytes[0..6] != b"CSVLN1" {
            return Err(csv_core::Error::InvalidInput("invalid CSVLN1 header".into()));
        }
        let mut idx = 6;
        let epoch = u64::from_le_bytes(bytes[idx..idx + 8].try_into().unwrap());
        idx += 8;
        let mut prev_chain_head = [0u8; 32];
        prev_chain_head.copy_from_slice(&bytes[idx..idx + 32]);
        idx += 32;
        let mut chain_head = [0u8; 32];
        chain_head.copy_from_slice(&bytes[idx..idx + 32]);
        idx += 32;
        let reg_len = u32::from_le_bytes(bytes[idx..idx + 4].try_into().unwrap()) as usize;
        idx += 4;
        let mut registrations = Vec::with_capacity(reg_len.min(1024));
        for _ in 0..reg_len {
            if bytes.len() < idx + 32 + 32 + 8 + 4 {
                return Err(csv_core::Error::InvalidInput("truncated registration".into()));
            }
            let mut asset = [0u8; 32];
            asset.copy_from_slice(&bytes[idx..idx + 32]);
            idx += 32;
            let mut issuer_pk = [0u8; 32];
            issuer_pk.copy_from_slice(&bytes[idx..idx + 32]);
            idx += 32;
            let cap = u64::from_le_bytes(bytes[idx..idx + 8].try_into().unwrap());
            idx += 8;
            let sig_len = u32::from_le_bytes(bytes[idx..idx + 4].try_into().unwrap()) as usize;
            idx += 4;
            if bytes.len() < idx + sig_len {
                return Err(csv_core::Error::InvalidInput("truncated reg sig".into()));
            }
            let issuer_sig = bytes[idx..idx + sig_len].to_vec();
            idx += sig_len;
            registrations.push(AssetRegRecord {
                asset,
                issuer_pk,
                cap,
                issuer_sig,
            });
        }
        if bytes.len() < idx + 4 {
            return Err(csv_core::Error::InvalidInput("truncated mint count".into()));
        }
        let mint_len = u32::from_le_bytes(bytes[idx..idx + 4].try_into().unwrap()) as usize;
        idx += 4;
        let mut mints = Vec::with_capacity(mint_len.min(1024));
        for _ in 0..mint_len {
            if bytes.len() < idx + 32 + 32 + 32 + 24 + 4 {
                return Err(csv_core::Error::InvalidInput("truncated mint".into()));
            }
            let mut asset = [0u8; 32];
            asset.copy_from_slice(&bytes[idx..idx + 32]);
            idx += 32;
            let mut issuer_pk = [0u8; 32];
            issuer_pk.copy_from_slice(&bytes[idx..idx + 32]);
            idx += 32;
            let mut note_cm = [0u8; 32];
            note_cm.copy_from_slice(&bytes[idx..idx + 32]);
            idx += 32;
            let before = u64::from_le_bytes(bytes[idx..idx + 8].try_into().unwrap());
            let after = u64::from_le_bytes(bytes[idx + 8..idx + 16].try_into().unwrap());
            let cap = u64::from_le_bytes(bytes[idx + 16..idx + 24].try_into().unwrap());
            idx += 24;
            let sig_len = u32::from_le_bytes(bytes[idx..idx + 4].try_into().unwrap()) as usize;
            idx += 4;
            if bytes.len() < idx + sig_len {
                return Err(csv_core::Error::InvalidInput("truncated mint sig".into()));
            }
            let issuer_sig = bytes[idx..idx + sig_len].to_vec();
            idx += sig_len;
            mints.push(MintRecord {
                asset,
                issuer_pk,
                note_cm,
                before,
                after,
                cap,
                issuer_sig,
            });
        }
        if bytes.len() < idx + 4 {
            return Err(csv_core::Error::InvalidInput("truncated nf count".into()));
        }
        let nf_len = u32::from_le_bytes(bytes[idx..idx + 4].try_into().unwrap()) as usize;
        idx += 4;
        if bytes.len() != idx + nf_len * 32 {
            return Err(csv_core::Error::InvalidInput("invalid nf section length".into()));
        }
        let mut nullifiers = Vec::with_capacity(nf_len.min(4096));
        for chunk in bytes[idx..].chunks_exact(32) {
            let mut nf = [0u8; 32];
            nf.copy_from_slice(chunk);
            nullifiers.push(nf);
        }
        Ok(Self {
            epoch,
            prev_chain_head,
            chain_head,
            registrations,
            mints,
            nullifiers,
        })
    }
}

/// Epoch chain verifier implementing `csv_core::EpochVerifier` for `bitcoin-csv-lean`.
#[derive(Clone, Debug, Default)]
pub struct LeanEpochVerifier {
    pub next_epoch: u64,
    pub chain_head: Digest32,
    pub spent_nullifiers: BTreeSet<Digest32>,
}

impl EpochVerifier for LeanEpochVerifier {
    type Epoch = SealedLeanEpoch;
    type Verified = u64;

    fn new_verifier() -> Self {
        Self::default()
    }

    fn next_epoch(&self) -> u64 {
        self.next_epoch
    }

    fn decode_epoch(bytes: &[u8]) -> Result<Self::Epoch, csv_core::Error> {
        SealedLeanEpoch::from_bytes(bytes)
    }

    fn encode_epoch(epoch: &Self::Epoch) -> Result<Vec<u8>, csv_core::Error> {
        Ok(epoch.to_bytes())
    }

    fn verify_next_epoch(&mut self, epoch: &Self::Epoch) -> Result<Self::Verified, csv_core::Error> {
        if epoch.epoch != self.next_epoch || epoch.prev_chain_head != self.chain_head {
            return Err(csv_core::Error::InvalidInput("epoch chain discontinuity".into()));
        }
        for r in &epoch.registrations {
            let h = compute_reg_sighash32(&r.asset, &r.issuer_pk, r.cap, epoch.epoch, &epoch.prev_chain_head);
            if !verify_issuer_sig(&r.issuer_pk, &h, &r.issuer_sig) {
                return Err(csv_core::Error::InvalidInput("invalid SLH-DSA reg sig".into()));
            }
        }
        for m in &epoch.mints {
            if m.after < m.before || m.after > m.cap {
                return Err(csv_core::Error::InvalidInput("mint cap exceeded".into()));
            }
            let h = compute_mint_sighash32(
                &m.asset,
                &m.note_cm,
                m.before,
                m.after,
                m.cap,
                epoch.epoch,
                &epoch.prev_chain_head,
            );
            if !verify_issuer_sig(&m.issuer_pk, &h, &m.issuer_sig) {
                return Err(csv_core::Error::InvalidInput("invalid SLH-DSA mint sig".into()));
            }
        }
        for nf in &epoch.nullifiers {
            if !self.spent_nullifiers.insert(*nf) {
                return Err(csv_core::Error::InvalidInput("duplicate nullifier".into()));
            }
        }
        self.next_epoch += 1;
        self.chain_head = epoch.chain_head;
        Ok(epoch.epoch)
    }

    fn to_checkpoint_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(8 + 32 + 4 + self.spent_nullifiers.len() * 32);
        out.extend_from_slice(&self.next_epoch.to_le_bytes());
        out.extend_from_slice(&self.chain_head);
        out.extend_from_slice(&(self.spent_nullifiers.len() as u32).to_le_bytes());
        for nf in &self.spent_nullifiers {
            out.extend_from_slice(nf);
        }
        out
    }

    fn from_checkpoint_bytes(bytes: &[u8]) -> Result<Self, csv_core::Error> {
        if bytes.len() < 44 {
            return Err(csv_core::Error::InvalidInput("truncated LeanEpochVerifier".into()));
        }
        let next_epoch = u64::from_le_bytes(bytes[0..8].try_into().unwrap());
        let mut chain_head = [0u8; 32];
        chain_head.copy_from_slice(&bytes[8..40]);
        let count = u32::from_le_bytes(bytes[40..44].try_into().unwrap()) as usize;
        if bytes.len() != 44 + count * 32 {
            return Err(csv_core::Error::InvalidInput("invalid checkpoint nullifier len".into()));
        }
        let mut spent_nullifiers = BTreeSet::new();
        for chunk in bytes[44..].chunks_exact(32) {
            let mut nf = [0u8; 32];
            nf.copy_from_slice(chunk);
            spent_nullifiers.insert(nf);
        }
        Ok(Self {
            next_epoch,
            chain_head,
            spent_nullifiers,
        })
    }
}
