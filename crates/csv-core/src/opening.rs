//! Authenticated encrypted note-opening delivery for plain and stateful outputs.
//!
//! When the `ml-kem` feature is enabled (default), uses FIPS 203 ML-KEM-768
//! (`1,184 B` encapsulation key, `1,088 B` ciphertext) + domain-separated
//! BLAKE2b-256 KDF + XChaCha20-Poly1305 AEAD bound to the canonical 32-byte
//! note commitment `cm` in the AAD.

#[cfg(feature = "ml-kem")]
use chacha20poly1305::aead::{Aead, KeyInit, Payload};
#[cfg(feature = "ml-kem")]
use chacha20poly1305::{XChaCha20Poly1305, XNonce};
#[cfg(feature = "ml-kem")]
use rand::Rng;

use crate::types::{Digest32, Error};

pub const MLKEM768_EK_BYTES: usize = 1184;
pub const MLKEM768_CT_BYTES: usize = 1088;
pub const XNONCE_LEN: usize = 24;
pub const OPENING_PLAIN_LEN: usize = 137;
pub const OPENING_STATEFUL_LEN: usize = 201;

const OPENING_VERSION: u8 = 2;
#[cfg(feature = "ml-kem")]
const OPENING_KDF_PERSONAL: &[u8] = b"cmyk-open-kem-v2";
#[cfg(feature = "ml-kem")]
const OPENING_AAD_PREFIX: &[u8] = b"cmyk-opening-kem-v2";

/// Canonical note opening payload shared across backends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoteOpening {
    pub asset: Digest32,
    pub value: u64,
    pub owner: Digest32,
    pub rho: Digest32,
    pub is_stateful: bool,
    pub contract_id: Digest32,
    pub params_hash: Digest32,
}

impl NoteOpening {
    pub fn encode(&self) -> Vec<u8> {
        let cap = if self.is_stateful {
            OPENING_STATEFUL_LEN
        } else {
            OPENING_PLAIN_LEN
        };
        let mut out = Vec::with_capacity(cap);
        out.push(if self.is_stateful { 1 } else { 0 });
        out.extend_from_slice(&self.asset);
        out.extend_from_slice(&self.value.to_le_bytes());
        out.extend_from_slice(&self.owner);
        out.extend_from_slice(&self.rho);
        out.extend_from_slice(&[0u8; 32]); // reserved / padding for v2 layout
        if self.is_stateful {
            out.extend_from_slice(&self.contract_id);
            out.extend_from_slice(&self.params_hash);
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() != OPENING_PLAIN_LEN && bytes.len() != OPENING_STATEFUL_LEN {
            return Err(Error::Opening(format!(
                "invalid note opening payload length {}",
                bytes.len()
            )));
        }
        let is_stateful = match bytes[0] {
            0 if bytes.len() == OPENING_PLAIN_LEN => false,
            1 if bytes.len() == OPENING_STATEFUL_LEN => true,
            _ => return Err(Error::Opening("invalid note opening tag/length".into())),
        };
        let mut asset = [0u8; 32];
        asset.copy_from_slice(&bytes[1..33]);
        let value = u64::from_le_bytes(bytes[33..41].try_into().unwrap());
        let mut owner = [0u8; 32];
        owner.copy_from_slice(&bytes[41..73]);
        let mut rho = [0u8; 32];
        rho.copy_from_slice(&bytes[73..105]);
        let (contract_id, params_hash) = if is_stateful {
            let mut cid = [0u8; 32];
            let mut ph = [0u8; 32];
            cid.copy_from_slice(&bytes[137..169]);
            ph.copy_from_slice(&bytes[169..201]);
            (cid, ph)
        } else {
            ([0u8; 32], [0u8; 32])
        };
        Ok(Self {
            asset,
            value,
            owner,
            rho,
            is_stateful,
            contract_id,
            params_hash,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpeningPublicKey {
    pub ek: [u8; MLKEM768_EK_BYTES],
}

pub struct OpeningSecret {
    dk_seed: [u8; 64],
    ek: [u8; MLKEM768_EK_BYTES],
}

impl Drop for OpeningSecret {
    fn drop(&mut self) {
        for b in &mut self.dk_seed {
            // SAFETY: `b` is a valid, aligned, exclusively-owned `&mut u8`.
            unsafe { std::ptr::write_volatile(b, 0) };
        }
        std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
    }
}

/// Authenticated post-quantum encrypted note-opening envelope (`version = 2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EncryptedOpening {
    pub kem_ct: [u8; MLKEM768_CT_BYTES],
    pub nonce: [u8; XNONCE_LEN],
    pub ciphertext: Vec<u8>,
}

impl EncryptedOpening {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out =
            Vec::with_capacity(1 + MLKEM768_CT_BYTES + XNONCE_LEN + self.ciphertext.len());
        out.push(OPENING_VERSION);
        out.extend_from_slice(&self.kem_ct);
        out.extend_from_slice(&self.nonce);
        out.extend_from_slice(&self.ciphertext);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        const HEADER: usize = 1 + MLKEM768_CT_BYTES + XNONCE_LEN;
        if bytes.len() < HEADER + 16 {
            return Err(Error::Opening("encrypted opening too short".into()));
        }
        if bytes[0] != OPENING_VERSION {
            return Err(Error::Opening(format!(
                "unsupported opening version {}",
                bytes[0]
            )));
        }
        let ct_len = bytes.len() - HEADER;
        if ct_len != OPENING_PLAIN_LEN + 16 && ct_len != OPENING_STATEFUL_LEN + 16 {
            return Err(Error::Opening(format!(
                "invalid encrypted opening ciphertext length {ct_len}"
            )));
        }
        let mut kem_ct = [0u8; MLKEM768_CT_BYTES];
        kem_ct.copy_from_slice(&bytes[1..1 + MLKEM768_CT_BYTES]);
        let mut nonce = [0u8; XNONCE_LEN];
        nonce.copy_from_slice(&bytes[1 + MLKEM768_CT_BYTES..HEADER]);
        Ok(Self {
            kem_ct,
            nonce,
            ciphertext: bytes[HEADER..].to_vec(),
        })
    }
}

#[cfg(feature = "ml-kem")]
mod kem_impl {
    use ml_kem::kem::{Decapsulate, Encapsulate, KeyExport};
    use ml_kem::{Ciphertext, DecapsulationKey, EncapsulationKey, MlKem768, Seed};

    use super::*;

    pub fn derive_kem_keypair(wallet_seed: &[u8; 32]) -> ([u8; 64], Vec<u8>) {
        let mut d_hash = blake2b_simd::Params::new()
            .hash_length(32)
            .personal(b"cmyk-mlkem-d-v1\0")
            .hash(wallet_seed);
        let mut z_hash = blake2b_simd::Params::new()
            .hash_length(32)
            .personal(b"cmyk-mlkem-z-v1\0")
            .hash(wallet_seed);
        let mut seed_bytes = [0u8; 64];
        seed_bytes[..32].copy_from_slice(d_hash.as_bytes());
        seed_bytes[32..].copy_from_slice(z_hash.as_bytes());
        let _ = (&mut d_hash, &mut z_hash);

        let seed: Seed = seed_bytes.into();
        let dk = DecapsulationKey::<MlKem768>::from_seed(seed);
        let ek_bytes = dk.encapsulation_key().to_bytes().to_vec();
        (seed_bytes, ek_bytes)
    }

    pub fn kem_encapsulate(ek_bytes: &[u8]) -> Result<(Vec<u8>, [u8; 32]), Error> {
        if ek_bytes.len() != MLKEM768_EK_BYTES {
            return Err(Error::Opening("invalid ML-KEM-768 encapsulation key length".into()));
        }
        let ek_arr: &[u8; MLKEM768_EK_BYTES] = ek_bytes
            .try_into()
            .map_err(|_| Error::Opening("bad ek len".into()))?;
        let ek = EncapsulationKey::<MlKem768>::new(ek_arr.into())
            .map_err(|_| Error::Opening("invalid ML-KEM-768 encapsulation key".into()))?;
        let (ct, ss) = ek.encapsulate();
        let mut shared = [0u8; 32];
        shared.copy_from_slice(ss.as_slice());
        Ok((ct.as_slice().to_vec(), shared))
    }

    pub fn kem_decapsulate(seed_64: &[u8; 64], ct_bytes: &[u8]) -> Result<[u8; 32], Error> {
        if ct_bytes.len() != MLKEM768_CT_BYTES {
            return Err(Error::Opening("invalid ML-KEM-768 ciphertext length".into()));
        }
        let seed: Seed = (*seed_64).into();
        let dk = DecapsulationKey::<MlKem768>::from_seed(seed);
        let ct_arr: &[u8; MLKEM768_CT_BYTES] = ct_bytes
            .try_into()
            .map_err(|_| Error::Opening("bad ct len".into()))?;
        let ct: Ciphertext<MlKem768> = (*ct_arr).into();
        let ss = dk.decapsulate(&ct);
        let mut shared = [0u8; 32];
        shared.copy_from_slice(ss.as_slice());
        Ok(shared)
    }
}

pub fn derive_opening_sk(seed: &[u8; 32]) -> OpeningSecret {
    #[cfg(feature = "ml-kem")]
    {
        let (dk_seed, ek_vec) = kem_impl::derive_kem_keypair(seed);
        let ek: [u8; MLKEM768_EK_BYTES] = ek_vec
            .try_into()
            .expect("derive_kem_keypair always yields 1184-byte ML-KEM-768 ek");
        OpeningSecret { dk_seed, ek }
    }
    #[cfg(not(feature = "ml-kem"))]
    {
        let mut dk_seed = [0u8; 64];
        dk_seed[..32].copy_from_slice(seed);
        OpeningSecret {
            dk_seed,
            ek: [0u8; MLKEM768_EK_BYTES],
        }
    }
}

pub fn opening_public_key(sk: &OpeningSecret) -> OpeningPublicKey {
    OpeningPublicKey { ek: sk.ek }
}

#[cfg(feature = "ml-kem")]
fn derive_shared_aead_key(
    shared: &[u8; 32],
    kem_ct: &[u8; MLKEM768_CT_BYTES],
    recipient: &OpeningPublicKey,
    cm: &Digest32,
) -> [u8; 32] {
    let mut state = blake2b_simd::Params::new()
        .hash_length(32)
        .personal(OPENING_KDF_PERSONAL)
        .to_state();
    state.update(shared);
    state.update(kem_ct);
    state.update(&recipient.ek);
    state.update(cm);
    let hash = state.finalize();
    let mut key = [0u8; 32];
    key.copy_from_slice(hash.as_bytes());
    key
}

#[cfg(feature = "ml-kem")]
fn opening_aad(
    cm: &Digest32,
    kem_ct: &[u8; MLKEM768_CT_BYTES],
    recipient: &OpeningPublicKey,
) -> Vec<u8> {
    let mut aad = Vec::with_capacity(
        OPENING_AAD_PREFIX.len() + 32 + MLKEM768_CT_BYTES + MLKEM768_EK_BYTES,
    );
    aad.extend_from_slice(OPENING_AAD_PREFIX);
    aad.extend_from_slice(cm);
    aad.extend_from_slice(kem_ct);
    aad.extend_from_slice(&recipient.ek);
    aad
}

/// Encrypts a note opening to `recipient` bound to commitment `cm`.
pub fn encrypt_opening(
    recipient: &OpeningPublicKey,
    cm: &Digest32,
    opening: &NoteOpening,
) -> Result<EncryptedOpening, Error> {
    #[cfg(not(feature = "ml-kem"))]
    {
        let _ = (recipient, cm, opening);
        Err(Error::Opening("ml-kem feature disabled".into()))
    }
    #[cfg(feature = "ml-kem")]
    {
        let (ct_vec, shared) = kem_impl::kem_encapsulate(&recipient.ek)?;
        let kem_ct: [u8; MLKEM768_CT_BYTES] = ct_vec
            .try_into()
            .map_err(|_| Error::Opening("unexpected ML-KEM ciphertext size".into()))?;
        let aead_key = derive_shared_aead_key(&shared, &kem_ct, recipient, cm);
        let mut nonce = [0u8; XNONCE_LEN];
        rand::rng().fill_bytes(&mut nonce);
        let aad = opening_aad(cm, &kem_ct, recipient);
        let plaintext = opening.encode();
        let cipher = XChaCha20Poly1305::new((&aead_key).into());
        let ciphertext = cipher
            .encrypt(
                XNonce::from_slice(&nonce),
                Payload {
                    msg: &plaintext,
                    aad: &aad,
                },
            )
            .map_err(|_| Error::Opening("AEAD encryption failed".into()))?;
        Ok(EncryptedOpening {
            kem_ct,
            nonce,
            ciphertext,
        })
    }
}

/// Decrypts an encrypted note opening and verifies AAD binding to `cm`.
pub fn decrypt_opening(
    sk: &OpeningSecret,
    cm: &Digest32,
    encrypted: &EncryptedOpening,
) -> Result<NoteOpening, Error> {
    #[cfg(not(feature = "ml-kem"))]
    {
        let _ = (sk, cm, encrypted);
        Err(Error::Opening("ml-kem feature disabled".into()))
    }
    #[cfg(feature = "ml-kem")]
    {
        let shared = kem_impl::kem_decapsulate(&sk.dk_seed, &encrypted.kem_ct)?;
        let recipient = opening_public_key(sk);
        let aead_key = derive_shared_aead_key(&shared, &encrypted.kem_ct, &recipient, cm);
        let aad = opening_aad(cm, &encrypted.kem_ct, &recipient);
        let cipher = XChaCha20Poly1305::new((&aead_key).into());
        let plaintext = cipher
            .decrypt(
                XNonce::from_slice(&encrypted.nonce),
                Payload {
                    msg: &encrypted.ciphertext,
                    aad: &aad,
                },
            )
            .map_err(|_| Error::Opening("AEAD decryption failed".into()))?;
        NoteOpening::decode(&plaintext)
    }
}
