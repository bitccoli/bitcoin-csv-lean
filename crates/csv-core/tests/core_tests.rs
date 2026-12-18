#[cfg(feature = "ml-kem")]
use csv_core::{derive_opening_sk, opening_public_key};
use csv_core::{
    compute_issuer_pk, compute_mint_sighash32, compute_reg_sighash32, decode_op_return,
    encode_op_return, sign_issuer_sighash, verify_issuer_sig, NoteOpening, NullifierEntry,
};

#[test]
fn op_return_roundtrip() {
    let chain_end = [0x11u8; 32];
    let imt_root = [0x22u8; 32];
    let entries = vec![
        NullifierEntry {
            nf_e: [0x33u8; 32],
            tag: [0x44u8; 32],
        },
        NullifierEntry {
            nf_e: [0x55u8; 32],
            tag: [0x66u8; 32],
        },
    ];
    let encoded = encode_op_return(7, &chain_end, &imt_root, &entries);
    let (epoch, dec_chain, dec_imt, dec_entries) = decode_op_return(&encoded).unwrap();
    assert_eq!(epoch, 7);
    assert_eq!(dec_chain, chain_end);
    assert_eq!(dec_imt, imt_root);
    assert_eq!(dec_entries, entries);
}

#[test]
fn slh_dsa_issuer_roundtrip() {
    let secret = [0xABu8; 32];
    let pk = compute_issuer_pk(&secret);
    let asset = [0x01u8; 32];
    let prev = [0x00u8; 32];
    let reg_hash = compute_reg_sighash32(&asset, &pk, 1_000_000, 1, &prev);
    let sig = sign_issuer_sighash(&secret, &reg_hash);
    assert!(verify_issuer_sig(&pk, &reg_hash, &sig));

    let mint_hash = compute_mint_sighash32(&asset, &[0x99u8; 32], 0, 500, 1_000_000, 1, &prev);
    assert!(!verify_issuer_sig(&pk, &mint_hash, &sig));
}

#[cfg(feature = "ml-kem")]
#[test]
fn ml_kem_opening_roundtrip() {
    let seed = [0x77u8; 32];
    let sk = derive_opening_sk(&seed);
    let pk = opening_public_key(&sk);
    let cm = [0x88u8; 32];
    let opening = NoteOpening {
        asset: [0x01u8; 32],
        value: 42_000,
        owner: [0x02u8; 32],
        rho: [0x03u8; 32],
        is_stateful: false,
        contract_id: [0u8; 32],
        params_hash: [0u8; 32],
    };
    let enc = csv_core::encrypt_opening(&pk, &cm, &opening).unwrap();
    let dec = csv_core::decrypt_opening(&sk, &cm, &enc).unwrap();
    assert_eq!(dec, opening);
    assert!(csv_core::decrypt_opening(&sk, &[0x99u8; 32], &enc).is_err());
}

#[cfg(not(feature = "ml-kem"))]
#[test]
fn plain_opening_encode_decode_without_ml_kem() {
    let opening = NoteOpening {
        asset: [0x01u8; 32],
        value: 123,
        owner: [0x02u8; 32],
        rho: [0x03u8; 32],
        is_stateful: true,
        contract_id: [0x04u8; 32],
        params_hash: [0x05u8; 32],
    };
    let bytes = opening.encode();
    assert_eq!(NoteOpening::decode(&bytes).unwrap(), opening);
}
