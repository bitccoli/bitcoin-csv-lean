use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};

use csv_core::da::handle_da_conn;
use csv_core::{
    compute_issuer_pk, compute_mint_sighash32, compute_reg_sighash32, decode_op_return,
    decrypt_opening, derive_opening_sk, encode_op_return, encrypt_opening, opening_public_key,
    sign_issuer_sighash, AnchorCheckpoint, AssetRegRecord, EpochVerifier, MintRecord, NoteOpening,
    NullifierEntry, SpendProver, SpendVerifier,
};
use csv_pcc::{CovenantCertificate, LeanEpochVerifier, SealedLeanEpoch};
use csv_zk_vole::{
    build_depth8_merkle_path, compute_vole_note_cm, VoleShieldedBackend, VoleSpendWitness,
};

#[test]
fn end_to_end_bitcoin_csv_lean_vole_da_and_anchor() {
    // 1. SLH-DSA issuer registration & mint
    let issuer_secret = [0xAAu8; 32];
    let issuer_pk = compute_issuer_pk(&issuer_secret);
    let asset = [0x01u8; 32];
    let prev_head = [0u8; 32];

    let reg_hash = compute_reg_sighash32(&asset, &issuer_pk, 10_000, 0, &prev_head);
    let reg = AssetRegRecord {
        asset,
        issuer_pk,
        cap: 10_000,
        issuer_sig: sign_issuer_sighash(&issuer_secret, &reg_hash),
    };

    let cert = CovenantCertificate::payout64_owner_limb0_lock(700, 42);
    let cid = cert.contract_id();
    let alice_owner = [0x11u8; 32];
    let alice_rho = [0x22u8; 32];
    let in_cm = compute_vole_note_cm(&asset, 1000, &alice_owner, &alice_rho, &cid);

    let mint_hash = compute_mint_sighash32(&asset, &in_cm, 0, 1000, 10_000, 0, &prev_head);
    let mint = MintRecord {
        asset,
        issuer_pk,
        note_cm: in_cm,
        before: 0,
        after: 1000,
        cap: 10_000,
        issuer_sig: sign_issuer_sighash(&issuer_secret, &mint_hash),
    };

    // 2. VOLEitH shielded spend + Lean 4 PCC covenant
    let (epoch_root, merkle_siblings, merkle_dirs) = build_depth8_merkle_path(&[in_cm], 0);
    let bob_sk = derive_opening_sk(&[0x77u8; 32]);
    let bob_pk = opening_public_key(&bob_sk);
    let bob_owner = [0x33u8; 32];
    let bob_rho = [0x44u8; 32];

    let w = VoleSpendWitness {
        epoch: 0,
        epoch_root,
        prev_chain_head: prev_head,
        asset,
        in_value: 1000,
        in_owner: alice_owner,
        in_rho: alice_rho,
        out0_value: 700,
        out0_owner: bob_owner,
        out0_rho: bob_rho,
        out1_value: 290,
        out1_owner: alice_owner,
        out1_rho: [0x55u8; 32],
        fee: 10,
        merkle_siblings,
        merkle_dirs,
        covenant: Some(cert),
        ctx_hash: [0x66u8; 32],
    };
    let (bundle, stmt) = VoleShieldedBackend.prove_spend(&w).unwrap();
    VoleShieldedBackend.verify_spend(&bundle, &stmt).unwrap();

    // 3. ML-KEM-768 encrypted opening for Bob
    let opening = NoteOpening {
        asset,
        value: 700,
        owner: bob_owner,
        rho: bob_rho,
        is_stateful: false,
        contract_id: [0u8; 32],
        params_hash: [0u8; 32],
    };
    let enc_opening = encrypt_opening(&bob_pk, &stmt.out0_cm, &opening).unwrap();
    let dec_opening = decrypt_opening(&bob_sk, &stmt.out0_cm, &enc_opening).unwrap();
    assert_eq!(dec_opening, opening);

    // 4. Epoch sealing, Bitcoin OP_RETURN anchor, & AnchorCheckpoint
    let chain_head = [0x99u8; 32];
    let sealed = SealedLeanEpoch {
        epoch: 0,
        prev_chain_head: prev_head,
        chain_head,
        registrations: vec![reg],
        mints: vec![mint],
        nullifiers: vec![stmt.nullifier],
    };
    let blob = sealed.to_bytes();

    let payload = encode_op_return(
        0,
        &chain_head,
        &epoch_root,
        &[NullifierEntry {
            nf_e: stmt.nullifier,
            tag: stmt.out0_cm,
        }],
    );
    let (dec_ep, dec_head, dec_root, dec_entries) = decode_op_return(&payload).unwrap();
    assert_eq!((dec_ep, dec_head, dec_root), (0, chain_head, epoch_root));
    assert_eq!(dec_entries.len(), 1);

    let mut cp = AnchorCheckpoint::<LeanEpochVerifier>::new();
    let dec_sealed = LeanEpochVerifier::decode_epoch(&blob).unwrap();
    assert_eq!(cp.verifier.verify_next_epoch(&dec_sealed).unwrap(), 0);

    // 5. DA HTTP server (shared csv_core::da)
    let da_dir = std::env::temp_dir().join(format!("csv-lean-da-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&da_dir);
    std::fs::create_dir_all(&da_dir).unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let dir_c = da_dir.clone();
    let srv = std::thread::spawn(move || {
        for stream in listener.incoming().take(2).flatten() {
            handle_da_conn(stream, &dir_c, |b, e| {
                SealedLeanEpoch::from_bytes(b).is_ok_and(|s| s.epoch == e)
            });
        }
    });

    let mut post = TcpStream::connect(addr).unwrap();
    write!(
        post,
        "POST /epoch/0 HTTP/1.1\r\nHost: {addr}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        blob.len()
    )
    .unwrap();
    post.write_all(&blob).unwrap();
    let mut post_resp = String::new();
    post.read_to_string(&mut post_resp).unwrap();
    assert!(post_resp.starts_with("HTTP/1.1 200 OK"), "{post_resp}");
    let digest = post_resp.split("\r\n\r\n").nth(1).unwrap().trim();

    let mut get = TcpStream::connect(addr).unwrap();
    write!(
        get,
        "GET /epoch/0/{digest} HTTP/1.1\r\nHost: {addr}\r\nConnection: close\r\n\r\n"
    )
    .unwrap();
    let mut get_resp = Vec::new();
    get.read_to_end(&mut get_resp).unwrap();
    let body_pos = get_resp.windows(4).position(|w| w == b"\r\n\r\n").unwrap() + 4;
    assert_eq!(&get_resp[body_pos..], blob.as_slice());

    srv.join().unwrap();
    let _ = std::fs::remove_dir_all(&da_dir);
}
