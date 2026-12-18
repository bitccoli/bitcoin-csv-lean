//! `csv-zk-vole`: Post-quantum VOLE-in-the-Head (VOLEitH) shielded spend backend
//! for `bitcoin-csv-lean`.
//!
//! Proves private note-commitment openings, depth-8 Merkle membership, nullifier
//! derivation, and 64-bit value conservation in zero knowledge using LowMC-256
//! Davies-Meyer + QuickSilver VOLEitH, while delegating covenants to Lean 4 PCC (`csv-pcc`).

pub mod circuit;
pub mod gf128;
pub mod lowmc;
pub mod voleith;

use std::sync::OnceLock;

use csv_core::{Digest32, Error, SpendProver, SpendStatement, SpendVerifier, ZERO_DIGEST32};
use csv_pcc::{CovenantCertVerifier, CovenantCertificate, ExportedKernelCertVerifier};

use crate::circuit::{Circuit, Wire, WIRE_ZERO};
use crate::lowmc::{lowmc_dm_chain_circuit, lowmc_dm_chain_native};
use crate::voleith::{prove_circuit_with_eval, verify_circuit_with_publics, VoleProof};

pub const MERKLE_DEPTH: usize = 8;

const DOM_NOTE: u64 = 0x4353_5601;
const DOM_NF: u64 = 0x4353_5602;
const DOM_MERKLE: u64 = 0x4353_5603;

/// Computes canonical LowMC-256 Davies-Meyer note commitment.
pub fn compute_vole_note_cm(
    asset: &Digest32,
    value: u64,
    owner: &Digest32,
    rho: &Digest32,
    contract_id: &Digest32,
) -> Digest32 {
    let mut val_blk = [0u8; 32];
    val_blk[..8].copy_from_slice(&value.to_le_bytes());
    lowmc_dm_chain_native(DOM_NOTE, &[*asset, val_blk, *owner, *rho, *contract_id])
}

/// Computes canonical LowMC-256 Davies-Meyer nullifier.
pub fn compute_vole_nullifier(owner: &Digest32, rho: &Digest32) -> Digest32 {
    lowmc_dm_chain_native(DOM_NF, &[*owner, *rho])
}

/// Computes canonical LowMC-256 Davies-Meyer 2-to-1 Merkle node hash.
pub fn compute_vole_merkle_node(left: &Digest32, right: &Digest32) -> Digest32 {
    lowmc_dm_chain_native(DOM_MERKLE, &[*left, *right])
}

/// Builds a depth-8 Merkle root and path for `leaf` at `index`.
pub fn build_depth8_merkle_path(
    leaves: &[Digest32],
    index: usize,
) -> (Digest32, [Digest32; MERKLE_DEPTH], [u8; MERKLE_DEPTH]) {
    let size = 1usize << MERKLE_DEPTH;
    let mut layer = vec![[0u8; 32]; size];
    for (i, l) in leaves.iter().take(size).enumerate() {
        layer[i] = *l;
    }
    let mut siblings = [[0u8; 32]; MERKLE_DEPTH];
    let mut dirs = [0u8; MERKLE_DEPTH];
    let mut idx = index;
    for lvl in 0..MERKLE_DEPTH {
        siblings[lvl] = layer[idx ^ 1];
        dirs[lvl] = (idx & 1) as u8;
        let mut next = Vec::with_capacity(layer.len() / 2);
        for pair in layer.chunks_exact(2) {
            next.push(compute_vole_merkle_node(&pair[0], &pair[1]));
        }
        layer = next;
        idx >>= 1;
    }
    (layer[0], siblings, dirs)
}

#[derive(Clone, Debug)]
pub struct VoleSpendWitness {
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
    pub merkle_siblings: [Digest32; MERKLE_DEPTH],
    pub merkle_dirs: [u8; MERKLE_DEPTH],
    pub covenant: Option<CovenantCertificate>,
    pub ctx_hash: Digest32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VoleSpendBundle {
    pub vole_proof: VoleProof,
    pub covenant_wire: Option<Vec<u8>>,
}

impl VoleSpendBundle {
    pub fn to_bytes(&self) -> Vec<u8> {
        let vp = self.vole_proof.to_bytes();
        let cov = self.covenant_wire.as_deref().unwrap_or(&[]);
        let mut out = Vec::with_capacity(8 + vp.len() + cov.len());
        out.extend_from_slice(&(vp.len() as u32).to_le_bytes());
        out.extend_from_slice(&vp);
        out.extend_from_slice(&(cov.len() as u32).to_le_bytes());
        out.extend_from_slice(cov);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, &'static str> {
        if bytes.len() < 8 {
            return Err("VoleSpendBundle too short");
        }
        let vp_len = u32::from_le_bytes(bytes[..4].try_into().unwrap()) as usize;
        if bytes.len() < 8 + vp_len {
            return Err("VoleSpendBundle truncated vole proof");
        }
        let vole_proof = VoleProof::from_bytes(&bytes[4..4 + vp_len])?;
        let cov_len =
            u32::from_le_bytes(bytes[4 + vp_len..8 + vp_len].try_into().unwrap()) as usize;
        if bytes.len() != 8 + vp_len + cov_len {
            return Err("VoleSpendBundle length mismatch");
        }
        let covenant_wire = if cov_len == 0 {
            None
        } else {
            Some(bytes[8 + vp_len..].to_vec())
        };
        Ok(Self {
            vole_proof,
            covenant_wire,
        })
    }
}

fn alloc_witness_block32(c: &mut Circuit) -> [Wire; 256] {
    std::array::from_fn(|_| c.alloc_witness(0))
}

fn alloc_public_block32(c: &mut Circuit) -> [Wire; 256] {
    std::array::from_fn(|_| c.alloc_public())
}

fn u64_to_block_wires(val_bits: &[Wire; 64]) -> [Wire; 256] {
    let mut blk = [WIRE_ZERO; 256];
    blk[..64].copy_from_slice(val_bits);
    blk
}

fn assert_eq_block32_wires(c: &mut Circuit, a: &[Wire; 256], b: &[Wire; 256]) {
    for i in 0..256 {
        let diff = c.xor(a[i], b[i]);
        c.assert_zero(diff);
    }
}

fn const_block32_le(c: &Circuit, bytes: &[u8; 32]) -> [Wire; 256] {
    std::array::from_fn(|i| c.const_bit((bytes[i / 8] >> (i % 8)) & 1))
}

/// Static cached spend circuit topology (built once per process via `OnceLock`).
fn cached_spend_circuit() -> &'static Circuit {
    static CIRCUIT: OnceLock<Circuit> = OnceLock::new();
    CIRCUIT.get_or_init(|| {
        let mut c = Circuit::new();

        // Primary witness inputs (in fixed order matching `pack_primary_witness`)
        let asset = alloc_witness_block32(&mut c);
        let in_val = c.alloc_witness_u64_le(0);
        let in_owner = alloc_witness_block32(&mut c);
        let in_rho = alloc_witness_block32(&mut c);

        let out0_val = c.alloc_witness_u64_le(0);
        let out0_owner = alloc_witness_block32(&mut c);
        let out0_rho = alloc_witness_block32(&mut c);

        let out1_val = c.alloc_witness_u64_le(0);
        let out1_owner = alloc_witness_block32(&mut c);
        let out1_rho = alloc_witness_block32(&mut c);

        let mut merkle_sibs = [[WIRE_ZERO; 256]; MERKLE_DEPTH];
        let mut merkle_dirs = [WIRE_ZERO; MERKLE_DEPTH];
        for lvl in 0..MERKLE_DEPTH {
            merkle_sibs[lvl] = alloc_witness_block32(&mut c);
            merkle_dirs[lvl] = c.alloc_witness(0);
        }

        // Public inputs (in fixed order matching `pack_public_bits`)
        let fee_wires: [Wire; 64] = std::array::from_fn(|_| c.alloc_public());
        let cid_blk = alloc_public_block32(&mut c);
        let pub_in_cm = alloc_public_block32(&mut c);
        let pub_out0_cm = alloc_public_block32(&mut c);
        let pub_out1_cm = alloc_public_block32(&mut c);
        let pub_nf = alloc_public_block32(&mut c);
        let pub_root = alloc_public_block32(&mut c);

        // 1. 64-bit value conservation (out0 + out1 + fee == in_val, no overflow)
        let (s1, c1) = c.add_u64(&out0_val, &out1_val);
        let (s2, c2) = c.add_u64(&s1, &fee_wires);
        c.assert_zero(c1);
        c.assert_zero(c2);
        c.assert_eq_u64(&s2, &in_val);

        // 2. Input note commitment
        let in_val_blk = u64_to_block_wires(&in_val);
        let in_cm = lowmc_dm_chain_circuit(
            &mut c,
            DOM_NOTE,
            &[asset, in_val_blk, in_owner, in_rho, cid_blk],
        );
        assert_eq_block32_wires(&mut c, &in_cm, &pub_in_cm);

        // 3. Output 0 & Output 1 note commitments
        let zero_blk = const_block32_le(&c, &ZERO_DIGEST32);
        let out0_val_blk = u64_to_block_wires(&out0_val);
        let out0_cm = lowmc_dm_chain_circuit(
            &mut c,
            DOM_NOTE,
            &[asset, out0_val_blk, out0_owner, out0_rho, zero_blk],
        );
        assert_eq_block32_wires(&mut c, &out0_cm, &pub_out0_cm);

        let out1_val_blk = u64_to_block_wires(&out1_val);
        let out1_cm = lowmc_dm_chain_circuit(
            &mut c,
            DOM_NOTE,
            &[asset, out1_val_blk, out1_owner, out1_rho, zero_blk],
        );
        assert_eq_block32_wires(&mut c, &out1_cm, &pub_out1_cm);

        // 4. Nullifier derivation
        let nf = lowmc_dm_chain_circuit(&mut c, DOM_NF, &[in_owner, in_rho]);
        assert_eq_block32_wires(&mut c, &nf, &pub_nf);

        // 5. Depth-8 Merkle inclusion against public.epoch_root
        let mut cur = in_cm;
        for lvl in 0..MERKLE_DEPTH {
            let sib = merkle_sibs[lvl];
            let dir = merkle_dirs[lvl];
            let mut left = [WIRE_ZERO; 256];
            let mut right = [WIRE_ZERO; 256];
            for i in 0..256 {
                let diff = c.xor(cur[i], sib[i]);
                let sel = c.and(dir, diff);
                left[i] = c.xor(cur[i], sel);
                right[i] = c.xor(sib[i], sel);
            }
            cur = lowmc_dm_chain_circuit(&mut c, DOM_MERKLE, &[left, right]);
        }
        assert_eq_block32_wires(&mut c, &cur, &pub_root);

        c
    })
}

fn push_block32_bits(out: &mut Vec<u8>, b: &[u8; 32]) {
    for i in 0..256 {
        out.push((b[i / 8] >> (i % 8)) & 1);
    }
}

fn push_u64_bits(out: &mut Vec<u8>, v: u64) {
    for i in 0..64 {
        out.push(((v >> i) & 1) as u8);
    }
}

fn pack_primary_witness(w: &VoleSpendWitness) -> Vec<u8> {
    let mut out = Vec::with_capacity(4500);
    push_block32_bits(&mut out, &w.asset);
    push_u64_bits(&mut out, w.in_value);
    push_block32_bits(&mut out, &w.in_owner);
    push_block32_bits(&mut out, &w.in_rho);

    push_u64_bits(&mut out, w.out0_value);
    push_block32_bits(&mut out, &w.out0_owner);
    push_block32_bits(&mut out, &w.out0_rho);

    push_u64_bits(&mut out, w.out1_value);
    push_block32_bits(&mut out, &w.out1_owner);
    push_block32_bits(&mut out, &w.out1_rho);

    for lvl in 0..MERKLE_DEPTH {
        push_block32_bits(&mut out, &w.merkle_siblings[lvl]);
        out.push(w.merkle_dirs[lvl] & 1);
    }
    out
}

fn pack_public_bits(pub_in: &SpendStatement) -> Vec<u8> {
    let mut out = Vec::with_capacity(64 + 6 * 256);
    push_u64_bits(&mut out, pub_in.fee);
    push_block32_bits(&mut out, &pub_in.contract_id);
    push_block32_bits(&mut out, &pub_in.in_note_cm);
    push_block32_bits(&mut out, &pub_in.out0_cm);
    push_block32_bits(&mut out, &pub_in.out1_cm);
    push_block32_bits(&mut out, &pub_in.nullifier);
    push_block32_bits(&mut out, &pub_in.epoch_root);
    out
}

fn stmt_bind_bytes(pub_in: &SpendStatement) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 * 32 + 16);
    out.extend_from_slice(&pub_in.epoch.to_le_bytes());
    out.extend_from_slice(&pub_in.epoch_root);
    out.extend_from_slice(&pub_in.prev_chain_head);
    out.extend_from_slice(&pub_in.in_note_cm);
    out.extend_from_slice(&pub_in.out0_cm);
    out.extend_from_slice(&pub_in.out1_cm);
    out.extend_from_slice(&pub_in.nullifier);
    out.extend_from_slice(&pub_in.fee.to_le_bytes());
    out.extend_from_slice(&pub_in.contract_id);
    out.extend_from_slice(&pub_in.ctx_hash);
    out
}

/// VOLEitH shielded spend backend + Lean 4 PCC covenant verification.
#[derive(Clone, Copy, Debug, Default)]
pub struct VoleShieldedBackend;

impl SpendProver for VoleShieldedBackend {
    type Witness = VoleSpendWitness;
    type Proof = VoleSpendBundle;

    fn prove_spend(
        &self,
        w: &Self::Witness,
    ) -> Result<(Self::Proof, SpendStatement), Error> {
        let out_sum = w
            .out0_value
            .checked_add(w.out1_value)
            .and_then(|s| s.checked_add(w.fee))
            .ok_or_else(|| Error::InvalidInput("output sum overflow".into()))?;
        if out_sum != w.in_value {
            return Err(Error::InvalidInput("value conservation failed".into()));
        }
        let (contract_id, covenant_wire) = match &w.covenant {
            Some(cert) => (
                cert.contract_id(),
                Some(
                    cert.to_wire_ref()
                        .map_err(|e| Error::InvalidInput(e.to_string()))?,
                ),
            ),
            None => (ZERO_DIGEST32, None),
        };
        let in_note_cm =
            compute_vole_note_cm(&w.asset, w.in_value, &w.in_owner, &w.in_rho, &contract_id);
        let out0_cm = compute_vole_note_cm(
            &w.asset,
            w.out0_value,
            &w.out0_owner,
            &w.out0_rho,
            &ZERO_DIGEST32,
        );
        let out1_cm = compute_vole_note_cm(
            &w.asset,
            w.out1_value,
            &w.out1_owner,
            &w.out1_rho,
            &ZERO_DIGEST32,
        );
        let nullifier = compute_vole_nullifier(&w.in_owner, &w.in_rho);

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
        let circuit = cached_spend_circuit();
        let primary = pack_primary_witness(w);
        let publics = pack_public_bits(&stmt);
        let (wit_vals, wire_vals) = circuit.eval_cached(&primary, &publics);
        let ctx_bind = stmt_bind_bytes(&stmt);
        let vole_proof = prove_circuit_with_eval(circuit, &wit_vals, &wire_vals, &ctx_bind);
        Ok((
            VoleSpendBundle {
                vole_proof,
                covenant_wire,
            },
            stmt,
        ))
    }
}

impl SpendVerifier for VoleShieldedBackend {
    type Proof = VoleSpendBundle;

    fn verify_spend(&self, proof: &Self::Proof, public: &SpendStatement) -> Result<(), Error> {
        if public.contract_id != ZERO_DIGEST32 {
            let wire = proof
                .covenant_wire
                .as_ref()
                .ok_or_else(|| Error::InvalidInput("missing PCC covenant wire".into()))?;
            let cert = CovenantCertificate::from_wire(wire)
                .map_err(|e| Error::InvalidInput(e.to_string()))?;
            ExportedKernelCertVerifier
                .verify(&cert, &public.contract_id)
                .map_err(|e| Error::InvalidInput(e.to_string()))?;
        }
        let circuit = cached_spend_circuit();
        let publics = pack_public_bits(public);
        let ctx_bind = stmt_bind_bytes(public);
        verify_circuit_with_publics(circuit, &publics, &proof.vole_proof, &ctx_bind)
            .map_err(Error::Backend)
    }
}
