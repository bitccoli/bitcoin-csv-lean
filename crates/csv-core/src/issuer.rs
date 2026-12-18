//! Post-quantum FIPS 205 (`SLH-DSA-SHA2-128s`) issuer custody and supply-cap
//! authorization for asset registration and minting.

use slh_dsa::signature::{Keypair, Signer, Verifier};
use slh_dsa::{Sha2_128s, Signature, SigningKey, VerifyingKey};

use crate::types::Digest32;

/// Size in bytes of a FIPS 205 `SLH-DSA-SHA2-128s` verifying (public) key.
pub const SLH_DSA_128S_PK_BYTES: usize = 32;
/// Size in bytes of a FIPS 205 `SLH-DSA-SHA2-128s` signature.
pub const SLH_DSA_128S_SIG_BYTES: usize = 7_856;

/// Authorized asset registration signed by the issuer's `SLH-DSA-SHA2-128s` key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssetRegRecord {
    pub asset: Digest32,
    pub issuer_pk: [u8; SLH_DSA_128S_PK_BYTES],
    pub cap: u64,
    pub issuer_sig: Vec<u8>,
}

/// Authorized mint signed by the issuer's `SLH-DSA-SHA2-128s` key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MintRecord {
    pub asset: Digest32,
    pub issuer_pk: [u8; SLH_DSA_128S_PK_BYTES],
    pub note_cm: Digest32,
    pub before: u64,
    pub after: u64,
    pub cap: u64,
    pub issuer_sig: Vec<u8>,
}

/// Derives a deterministic FIPS 205 `SLH-DSA-SHA2-128s` signing key from a
/// 32-byte issuer secret using `BLAKE2b-384` (3 × 16-byte seeds: `sk_seed`,
/// `sk_prf`, `pk_seed`).
pub fn derive_issuer_sk(issuer_secret: &Digest32) -> SigningKey<Sha2_128s> {
    let h = blake2b_simd::Params::new()
        .hash_length(48)
        .personal(b"cmyk-slh128s-v1\0")
        .hash(issuer_secret);
    let b = h.as_bytes();
    SigningKey::<Sha2_128s>::slh_keygen_internal(&b[0..16], &b[16..32], &b[32..48])
}

/// Derives the 32-byte `SLH-DSA-SHA2-128s` verifying (public) key from `issuer_secret`.
pub fn compute_issuer_pk(issuer_secret: &Digest32) -> [u8; SLH_DSA_128S_PK_BYTES] {
    let sk = derive_issuer_sk(issuer_secret);
    let vk_bytes = sk.verifying_key().to_bytes();
    let mut out = [0u8; SLH_DSA_128S_PK_BYTES];
    out.copy_from_slice(vk_bytes.as_slice());
    out
}

/// Signs a 32-byte sighash with deterministic `SLH-DSA-SHA2-128s`.
pub fn sign_issuer_sighash(issuer_secret: &Digest32, sighash: &Digest32) -> Vec<u8> {
    let sk = derive_issuer_sk(issuer_secret);
    let sig: Signature<Sha2_128s> = sk.sign(sighash);
    sig.to_bytes().to_vec()
}

/// Verifies a `SLH-DSA-SHA2-128s` signature against a 32-byte `issuer_pk` and `sighash`.
pub fn verify_issuer_sig(
    issuer_pk: &[u8; SLH_DSA_128S_PK_BYTES],
    sighash: &Digest32,
    sig_bytes: &[u8],
) -> bool {
    let Ok(vk) = VerifyingKey::<Sha2_128s>::try_from(issuer_pk.as_slice()) else {
        return false;
    };
    let Ok(sig) = Signature::<Sha2_128s>::try_from(sig_bytes) else {
        return false;
    };
    vk.verify(sighash, &sig).is_ok()
}

/// Computes a canonical BLAKE2b-256 sighash for an asset registration.
pub fn compute_reg_sighash32(
    asset: &Digest32,
    issuer_pk: &[u8; SLH_DSA_128S_PK_BYTES],
    cap: u64,
    epoch: u64,
    prev_chain_head: &Digest32,
) -> Digest32 {
    let mut state = blake2b_simd::Params::new()
        .hash_length(32)
        .personal(b"csv-reg-sighash1")
        .to_state();
    state.update(asset);
    state.update(issuer_pk);
    state.update(&cap.to_le_bytes());
    state.update(&epoch.to_le_bytes());
    state.update(prev_chain_head);
    let mut out = [0u8; 32];
    out.copy_from_slice(state.finalize().as_bytes());
    out
}

/// Computes a canonical BLAKE2b-256 sighash for an authorized mint.
pub fn compute_mint_sighash32(
    asset: &Digest32,
    note_cm: &Digest32,
    before: u64,
    after: u64,
    cap: u64,
    epoch: u64,
    prev_chain_head: &Digest32,
) -> Digest32 {
    let mut state = blake2b_simd::Params::new()
        .hash_length(32)
        .personal(b"csv-mint-sighas1")
        .to_state();
    state.update(asset);
    state.update(note_cm);
    state.update(&before.to_le_bytes());
    state.update(&after.to_le_bytes());
    state.update(&cap.to_le_bytes());
    state.update(&epoch.to_le_bytes());
    state.update(prev_chain_head);
    let mut out = [0u8; 32];
    out.copy_from_slice(state.finalize().as_bytes());
    out
}
