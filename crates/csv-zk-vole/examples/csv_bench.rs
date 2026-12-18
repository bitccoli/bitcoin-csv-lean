//! Release benchmark for `bitcoin-csv-lean` (Lean 4 PCC public & Lean PCC + VOLEitH shielded).
//!
//! `RUSTC_WRAPPER="" cargo run --release --offline -p csv-zk-vole --example csv_bench`

use std::time::Instant;

use csv_core::{SpendProver, SpendVerifier, ZERO_DIGEST32};
use csv_pcc::{
    CovenantCertVerifier, CovenantCertificate, ExportedKernelCertVerifier, PublicLeanBackend,
    PublicLeanWitness,
};
use csv_zk_vole::{
    build_depth8_merkle_path, compute_vole_note_cm, VoleShieldedBackend, VoleSpendWitness,
};

fn median_ms(samples: &mut [f64]) -> f64 {
    samples.sort_by(|a, b| a.total_cmp(b));
    samples[samples.len() / 2]
}

fn main() {
    let cert = CovenantCertificate::payout64_owner_limb0_lock(9_000, 4444);
    let cert_wire_full = cert.to_wire().unwrap();
    let cert_wire_ref = cert.to_wire_ref().unwrap();

    // Cold nanoda_lib Lean kernel verification (first call populates OnceLock cache)
    let t_cold = Instant::now();
    ExportedKernelCertVerifier
        .verify(&cert, &cert.contract_id())
        .unwrap();
    let cold_pcc_ms = t_cold.elapsed().as_secs_f64() * 1000.0;

    let t_warm = Instant::now();
    ExportedKernelCertVerifier
        .verify(&cert, &cert.contract_id())
        .unwrap();
    let warm_pcc_ms = t_warm.elapsed().as_secs_f64() * 1000.0;

    println!(
        "lean_pcc_kernel: full_export_gzip={} B, ref_wire={} B, cold_verify={:.2} ms, cached_verify={:.4} ms",
        cert_wire_full.len(),
        cert_wire_ref.len(),
        cold_pcc_ms,
        warm_pcc_ms
    );

    // 1. Public Lean PCC covenant transfer (zero ZK)
    let pub_w = PublicLeanWitness {
        epoch: 5,
        epoch_root: [0x11; 32],
        prev_chain_head: [0x99; 32],
        asset: [0x07; 32],
        in_value: 10_000,
        in_owner: [0x22; 32],
        in_rho: [0x33; 32],
        out0_value: 9_000,
        out0_owner: [0x44; 32],
        out0_rho: [0x55; 32],
        out1_value: 900,
        out1_owner: [0x22; 32],
        out1_rho: [0x66; 32],
        fee: 100,
        covenant: Some(cert.clone()),
        ctx_hash: ZERO_DIGEST32,
    };
    let mut pub_prove = Vec::new();
    let mut pub_verify = Vec::new();
    for _ in 0..5 {
        let t0 = Instant::now();
        let (p, s) = PublicLeanBackend.prove_spend(&pub_w).unwrap();
        pub_prove.push(t0.elapsed().as_secs_f64() * 1000.0);
        let t1 = Instant::now();
        PublicLeanBackend.verify_spend(&p, &s).unwrap();
        pub_verify.push(t1.elapsed().as_secs_f64() * 1000.0);
    }
    println!(
        "lean_public_covenant_transfer: wire_ref={} B, prove_median={:.3} ms, verify_median={:.3} ms",
        cert_wire_ref.len() + 312,
        median_ms(&mut pub_prove),
        median_ms(&mut pub_verify)
    );

    // 2. VOLEitH shielded plain transfer
    let asset = [0x07; 32];
    let in_owner = [0x22; 32];
    let in_rho = [0x33; 32];
    let plain_cm = compute_vole_note_cm(&asset, 10_000, &in_owner, &in_rho, &ZERO_DIGEST32);
    let (plain_root, p_sibs, p_dirs) = build_depth8_merkle_path(&[plain_cm], 0);
    let w_plain = VoleSpendWitness {
        epoch: 5,
        epoch_root: plain_root,
        prev_chain_head: [0x99; 32],
        asset,
        in_value: 10_000,
        in_owner,
        in_rho,
        out0_value: 9_000,
        out0_owner: [0x44; 32],
        out0_rho: [0x55; 32],
        out1_value: 900,
        out1_owner: in_owner,
        out1_rho: [0x66; 32],
        fee: 100,
        merkle_siblings: p_sibs,
        merkle_dirs: p_dirs,
        covenant: None,
        ctx_hash: ZERO_DIGEST32,
    };

    let mut vp_prove = Vec::new();
    let mut vp_verify = Vec::new();
    let mut vp_bytes = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let (b, s) = VoleShieldedBackend.prove_spend(&w_plain).unwrap();
        vp_prove.push(t0.elapsed().as_secs_f64() * 1000.0);
        vp_bytes = b.to_bytes().len();
        let t1 = Instant::now();
        VoleShieldedBackend.verify_spend(&b, &s).unwrap();
        vp_verify.push(t1.elapsed().as_secs_f64() * 1000.0);
    }
    println!(
        "vole_plain_transfer: proof_bytes={vp_bytes} B, prove_median={:.2} ms, verify_median={:.2} ms",
        median_ms(&mut vp_prove),
        median_ms(&mut vp_verify)
    );

    // 3. VOLEitH shielded + Lean PCC covenant transfer
    let cid = cert.contract_id();
    let cov_cm = compute_vole_note_cm(&asset, 10_000, &in_owner, &in_rho, &cid);
    let (cov_root, c_sibs, c_dirs) = build_depth8_merkle_path(&[cov_cm], 0);
    let w_cov = VoleSpendWitness {
        epoch: 5,
        epoch_root: cov_root,
        prev_chain_head: [0x99; 32],
        asset,
        in_value: 10_000,
        in_owner,
        in_rho,
        out0_value: 9_000,
        out0_owner: [0x44; 32],
        out0_rho: [0x55; 32],
        out1_value: 900,
        out1_owner: in_owner,
        out1_rho: [0x66; 32],
        fee: 100,
        merkle_siblings: c_sibs,
        merkle_dirs: c_dirs,
        covenant: Some(cert),
        ctx_hash: ZERO_DIGEST32,
    };

    let mut vc_prove = Vec::new();
    let mut vc_verify = Vec::new();
    let mut vc_bytes = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let (b, s) = VoleShieldedBackend.prove_spend(&w_cov).unwrap();
        vc_prove.push(t0.elapsed().as_secs_f64() * 1000.0);
        vc_bytes = b.to_bytes().len();
        let t1 = Instant::now();
        VoleShieldedBackend.verify_spend(&b, &s).unwrap();
        vc_verify.push(t1.elapsed().as_secs_f64() * 1000.0);
    }
    println!(
        "vole_pcc_covenant_transfer: proof_bytes={vc_bytes} B, prove_median={:.2} ms, verify_median={:.2} ms",
        median_ms(&mut vc_prove),
        median_ms(&mut vc_verify)
    );
}
