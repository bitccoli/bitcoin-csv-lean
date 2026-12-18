use csv_core::{EpochVerifier, SpendProver, SpendVerifier};
use csv_pcc::{
    CovenantCertVerifier, CovenantCertificate, CovenantOp, ExportedKernelCertVerifier,
    LeanEpochVerifier, PublicLeanBackend, PublicLeanWitness, SealedLeanEpoch,
};

#[test]
fn exported_lean_pcc_verifies_in_process_with_nanoda() {
    let verifier = ExportedKernelCertVerifier;
    for cert in [
        CovenantCertificate::payout64_owner_limb0_lock(70_000, 123_456),
        CovenantCertificate::state_limb0_guard(55),
    ] {
        let wire = cert.to_wire().unwrap();
        let reference = cert.to_wire_ref().unwrap();
        assert_eq!(reference.len(), if wire.len() > 500_000 { 46 } else { 38 });
        let decoded = CovenantCertificate::from_wire(&wire).unwrap();
        verifier.verify(&decoded, &cert.contract_id()).unwrap();

        let mut bad_ops = decoded.clone();
        bad_ops.ops[0] = CovenantOp::Nop;
        assert!(verifier.verify(&bad_ops, &cert.contract_id()).is_err());
    }
}

#[test]
fn public_lean_spend_with_pcc_roundtrip_and_rejects_inflation() {
    let cert = CovenantCertificate::payout64_owner_limb0_lock(700, 42);
    let w = PublicLeanWitness {
        epoch: 0,
        epoch_root: [0x11; 32],
        prev_chain_head: [0u8; 32],
        asset: [0x01; 32],
        in_value: 1000,
        in_owner: [0xAA; 32],
        in_rho: [0xBB; 32],
        out0_value: 700,
        out0_owner: [0xCC; 32],
        out0_rho: [0xDD; 32],
        out1_value: 290,
        out1_owner: [0xAA; 32],
        out1_rho: [0xEE; 32],
        fee: 10,
        covenant: Some(cert),
        ctx_hash: [0x22; 32],
    };
    let (proof, stmt) = PublicLeanBackend.prove_spend(&w).unwrap();
    PublicLeanBackend.verify_spend(&proof, &stmt).unwrap();

    let mut bad_proof = proof.clone();
    bad_proof.out0_value += 1;
    assert!(PublicLeanBackend.verify_spend(&bad_proof, &stmt).is_err());
}

#[test]
fn lean_epoch_verifier_roundtrip() {
    let mut v = LeanEpochVerifier::new_verifier();
    let e0 = SealedLeanEpoch {
        epoch: 0,
        prev_chain_head: [0u8; 32],
        chain_head: [0x42; 32],
        registrations: vec![],
        mints: vec![],
        nullifiers: vec![[0x99; 32]],
    };
    let enc = LeanEpochVerifier::encode_epoch(&e0).unwrap();
    let dec = LeanEpochVerifier::decode_epoch(&enc).unwrap();
    assert_eq!(v.verify_next_epoch(&dec).unwrap(), 0);
    assert!(v.verify_next_epoch(&dec).is_err());
    let cp = v.to_checkpoint_bytes();
    let v2 = LeanEpochVerifier::from_checkpoint_bytes(&cp).unwrap();
    assert_eq!(v2.next_epoch(), 1);
}
