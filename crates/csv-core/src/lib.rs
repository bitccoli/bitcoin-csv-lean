//! `csv-core`: Shared Bitcoin Client-Side Validation (CSV) core.
//!
//! Identical across `bitcoin-csv-plonky3` and `bitcoin-csv-lean`:
//! - Canonical 32-byte types and `SpendProver` / `SpendVerifier` / `EpochVerifier` traits
//! - Bitcoin L1 anchoring (`OP_RETURN` / Taproot), reorg-aware `AnchorCheckpoint`, and `BitcoinCore` RPC
//! - Post-quantum `SLH-DSA-SHA2-128s` issuer custody & mint authorization
//! - Encrypted note-opening delivery (optional FIPS 203 `ML-KEM-768` + `XChaCha20-Poly1305`)
//! - HTTP Data Availability (DA) server (`csv-node`)

pub mod anchor;
pub mod da;
pub mod issuer;
pub mod opening;
pub mod traits;
pub mod types;

pub use anchor::{
    decode_op_return, encode_op_return, AnchorCheckpoint, AnchorMode, AnchorPosition,
    AnchorSelection, BitcoinCore, ChainSnapshot, NullifierEntry, MAX_PUBLICATION_WEIGHT,
    MAX_TOTAL_EPOCH_WIRE_BYTES, OP_RETURN_MAGIC, OP_RETURN_VERSION, PUBLICATION_VERSION,
};
pub use issuer::{
    compute_issuer_pk, compute_mint_sighash32, compute_reg_sighash32, derive_issuer_sk,
    sign_issuer_sighash, verify_issuer_sig, AssetRegRecord, MintRecord, SLH_DSA_128S_PK_BYTES,
    SLH_DSA_128S_SIG_BYTES,
};
pub use opening::{
    decrypt_opening, derive_opening_sk, encrypt_opening, opening_public_key, EncryptedOpening,
    NoteOpening, OpeningPublicKey, OpeningSecret, OPENING_PLAIN_LEN, OPENING_STATEFUL_LEN,
};
pub use traits::{EpochVerifier, SpendProver, SpendVerifier};
pub use types::{Digest32, Error, SpendStatement, ZERO_DIGEST32};
