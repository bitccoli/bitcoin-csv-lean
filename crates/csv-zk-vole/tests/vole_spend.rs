use csv_core::{SpendProver, SpendVerifier, ZERO_DIGEST32};
use csv_pcc::CovenantCertificate;
use csv_zk_vole::{
    build_depth8_merkle_path, compute_vole_note_cm, VoleShieldedBackend, VoleSpendBundle,
    VoleSpendWitness,
};

#[test]
fn voleith_shielded_spend_with_lean_pcc_and_tamper_rejection() {
    let asset = [0x11u8; 32];
    let in_owner = [0x22u8; 32];
    let in_rho = [0x33u8; 32];
    let cert = CovenantCertificate::payout64_owner_limb0_lock(700, 42);
    let cid = cert.contract_id();

    let in_cm = compute_vole_note_cm(&asset, 1000, &in_owner, &in_rho, &cid);
    let leaves = vec![[0x01u8; 32], in_cm, [0x02u8; 32], [0x03u8; 32]];
    let (epoch_root, merkle_siblings, merkle_dirs) = build_depth8_merkle_path(&leaves, 1);

    let w = VoleSpendWitness {
        epoch: 1,
        epoch_root,
        prev_chain_head: [0x44u8; 32],
        asset,
        in_value: 1000,
        in_owner,
        in_rho,
        out0_value: 700,
        out0_owner: [0x55u8; 32],
        out0_rho: [0x66u8; 32],
        out1_value: 290,
        out1_owner: in_owner,
        out1_rho: [0x77u8; 32],
        fee: 10,
        merkle_siblings,
        merkle_dirs,
        covenant: Some(cert),
        ctx_hash: [0x88u8; 32],
    };

    let t0 = std::time::Instant::now();
    let (bundle, stmt) = VoleShieldedBackend.prove_spend(&w).unwrap();
    let prove_ms = t0.elapsed().as_millis();
    let wire = bundle.to_bytes();
    let decoded = VoleSpendBundle::from_bytes(&wire).unwrap();

    let t1 = std::time::Instant::now();
    VoleShieldedBackend.verify_spend(&decoded, &stmt).unwrap();
    let verify_ms = t1.elapsed().as_millis();

    eprintln!(
        "VOLEitH+PCC shielded spend: proof={} bytes, prove={} ms, verify={} ms",
        wire.len(),
        prove_ms,
        verify_ms
    );

    // Tampering public statement must fail
    let mut bad_stmt = stmt.clone();
    bad_stmt.fee += 1;
    assert!(VoleShieldedBackend.verify_spend(&decoded, &bad_stmt).is_err());

    let mut bad_root = stmt.clone();
    bad_root.epoch_root[0] ^= 1;
    assert!(VoleShieldedBackend.verify_spend(&decoded, &bad_root).is_err());

    // Plain spend (no covenant) also works
    let plain_cm = compute_vole_note_cm(&asset, 500, &in_owner, &in_rho, &ZERO_DIGEST32);
    let (plain_root, p_sibs, p_dirs) = build_depth8_merkle_path(&[plain_cm], 0);
    let w_plain = VoleSpendWitness {
        epoch: 2,
        epoch_root: plain_root,
        prev_chain_head: [0x44u8; 32],
        asset,
        in_value: 500,
        in_owner,
        in_rho,
        out0_value: 490,
        out0_owner: [0x55u8; 32],
        out0_rho: [0x66u8; 32],
        out1_value: 0,
        out1_owner: in_owner,
        out1_rho: [0x77u8; 32],
        fee: 10,
        merkle_siblings: p_sibs,
        merkle_dirs: p_dirs,
        covenant: None,
        ctx_hash: ZERO_DIGEST32,
    };
    let (p_bundle, p_stmt) = VoleShieldedBackend.prove_spend(&w_plain).unwrap();
    VoleShieldedBackend.verify_spend(&p_bundle, &p_stmt).unwrap();
}
