//! Backend-agnostic prover and verifier traits for Bitcoin CSV.

use crate::types::{Error, SpendStatement};

/// Produces a spend proof and its canonical public [`SpendStatement`].
pub trait SpendProver {
    type Witness;
    type Proof;

    fn prove_spend(&self, witness: &Self::Witness) -> Result<(Self::Proof, SpendStatement), Error>;
}

/// Verifies a spend proof against its canonical public [`SpendStatement`].
pub trait SpendVerifier {
    type Proof;

    fn verify_spend(&self, proof: &Self::Proof, public: &SpendStatement) -> Result<(), Error>;
}

/// Verifies sequential epoch bundles anchored on Bitcoin L1.
pub trait EpochVerifier: Clone + Sized {
    type Epoch;
    type Verified;

    fn new_verifier() -> Self;
    fn next_epoch(&self) -> u64;
    fn decode_epoch(bytes: &[u8]) -> Result<Self::Epoch, Error>;
    fn encode_epoch(epoch: &Self::Epoch) -> Result<Vec<u8>, Error>;
    fn verify_next_epoch(&mut self, epoch: &Self::Epoch) -> Result<Self::Verified, Error>;
    fn to_checkpoint_bytes(&self) -> Vec<u8>;
    fn from_checkpoint_bytes(bytes: &[u8]) -> Result<Self, Error>;
}
