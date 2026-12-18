# AGENTS.md — Guidance for AI Agents

This repository (`bitcoin-csv-lean`) is paired with its sibling repository [`bitccoli/bitcoin-csv-plonky3`](https://github.com/bitccoli/bitcoin-csv-plonky3) (cloned locally at `../bitcoin-csv-plonky3`). Together they compare two post-quantum engines over an **identical Bitcoin Client-Side Validation (CSV) core**.

## 1. Strict Boundary Rules (Do Not Cross-Contaminate)

| Aspect | `bitcoin-csv-lean` (this repo) | `bitcoin-csv-plonky3` (sibling repo) |
|---|---|---|
| **Runtime TCB** | Rust + in-process Lean 4 kernel (`nanoda_lib`) | **Pure Rust only** |
| **ZK Proof System** | VOLEitH (`csv-zk-vole`: depth-8 GGM + QuickSilver + `LowMC-256`) | Plonky3 `HidingFriPcs` (`KoalaBear` + `Poseidon2`) + WHIR |
| **Covenants** | Lean 4 PCC (`csv-pcc` checking `lean4export` `.ndjson.gz` certs) | `csv-vm` (32-slot assembly VM) inside `SpendVmAir` |
| **Forbidden deps** | **No** `p3-*`, `KoalaBear`, `Poseidon2` AIRs, or `cmyk-vm` | **No** Lean 4, `nanoda_lib`, `lean4export`, FFI, or VOLEitH |

## 2. Shared `crates/csv-core/` Parity Rule

`crates/csv-core/` (`1,545` Rust LOC) **must remain byte-for-byte identical** across both repositories:
- `anchor.rs` (Bitcoin L1 `OP_RETURN` / Taproot anchoring & reorg-aware `AnchorCheckpoint`)
- `issuer.rs` (`SLH-DSA-SHA2-128s` issuer custody & mint authorization)
- `opening.rs` (optional `ML-KEM-768` + `XChaCha20-Poly1305` encrypted note openings)
- `da.rs` (immutable HTTP DA server)
- `traits.rs` & `types.rs` (`Digest32`, `SpendStatement`, `SpendProver`, `SpendVerifier`, `EpochVerifier`)

If you modify anything in `crates/csv-core/`, mirror the exact change to `../bitcoin-csv-plonky3/crates/csv-core/` and verify:
```bash
./scripts/check_parity.sh
```

## 3. Lean 4 & VOLEitH Nuances

- **Lean proofs are NOT zero-knowledge**: `csv-pcc`'s `PublicLeanBackend` is transparent (public amounts/notes). Shielded transfers **must** go through `csv-zk-vole` (`VoleShieldedBackend`), which proves private note openings, depth-8 Merkle inclusion, nullifier derivation, and 64-bit conservation in ZK while delegating covenant checks to Lean 4 PCC.
- **No `lean` binary on recipient**: `ExportedKernelCertVerifier` in `csv-pcc` verifies gzipped `lean4export` NDJSON certs in-process using `nanoda_lib` (requiring `panic=unwind`).
- **Lean axiom hygiene**: `formal/` uses `leanprover/lean4:v4.14.0`. Any theorem changes must pass `lake build` and `lake env lean scripts/check_axioms.lean` with zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **`SLH-DSA` vs `ML-KEM`**: `SLH-DSA` is for issuer signatures; `ML-KEM-768` is for optional async note-opening encryption (`ml-kem` feature). They are not interchangeable.
- **Status**: Unaudited research prototype. Never fabricate benchmark numbers—re-run `csv_bench` in `--release` if code changes.

## 4. Build, Test & Benchmark

```bash
# Rust workspace tests (note: e2e_bitcoin_csv binds 127.0.0.1:0)
cargo test --workspace

# Lean 4 formal proofs & axiom check
cd formal && lake build && lake env lean scripts/check_axioms.lean

# Release benchmark
cargo run --release -p csv-zk-vole --example csv_bench
```

Commit as `bitccoli <360970347+bitccoli@users.noreply.github.com>`.
