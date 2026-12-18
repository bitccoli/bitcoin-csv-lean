# bitcoin-csv-lean

> **Status: Research Prototype / Unaudited.** Compares a **Lean 4 Proof-Carrying Covenants (PCC) + VOLEitH** engine against a pure-Rust **Plonky3 STARK** engine ([`bitccoli/bitcoin-csv-plonky3`](https://github.com/bitccoli/bitcoin-csv-plonky3)) over a byte-for-byte identical Bitcoin Client-Side Validation (CSV) core (`crates/csv-core`). Do not use in production.

## Architecture

```text
  Bitcoin L1 (OP_RETURN / Taproot Anchor + Reorg Cache)
  SLH-DSA-SHA2-128s Issuer Custody  ·  Optional ML-KEM-768 Openings  ·  HTTP DA
  ─────────────────────────────────────────────────────────────────────────────
  crates/csv-core  (byte-for-byte identical with bitccoli/bitcoin-csv-plonky3)
  ─────────────────────────────────────────────────────────────────────────────
  crates/csv-pcc           In-process Lean 4 kernel (nanoda_lib) PCC verifier
  crates/csv-zk-vole       LowMC-256 + QuickSilver VOLEitH shielded spend (~54 KB)
  formal/                  Lean 4.14.0 protocol specs & exported .ndjson.gz certs
```

- **Zero `lean` / `lake` binary required at runtime:** Recipients verify exported `lean4export` NDJSON covenant certificates in-process via `nanoda_lib` (~192 ms cold, ~0.7 ms cached).
- **Zero Plonky3 / zero custom VM:** Programmable covenants are proved directly in Lean 4; VOLEitH proves only the private shielded witness (note commitments, depth-8 Merkle membership, nullifier, 64-bit conservation).

## Snapshot Benchmarks (Apple M2 Pro, `--release`)

| Engine | Plain Transfer | Covenant Transfer |
|---|---:|---:|
| **`bitcoin-csv-lean`** (this repo, VOLEitH + Lean PCC) | 54,924 B · 101.74 ms prove · 58.60 ms verify | 54,970 B · 101.34 ms prove · 58.94 ms verify |
| **[`bitcoin-csv-plonky3`](https://github.com/bitccoli/bitcoin-csv-plonky3)** (STARK) | 530,195 B · 101.97 ms prove · 24.28 ms verify | 527,987 B · 203.06 ms prove · 23.61 ms verify |

## Quickstart

```bash
# Run all Rust tests (including nanoda_lib PCC + VOLEitH + DA end-to-end)
cargo test --workspace

# Verify Lean 4 formal proofs & axiom allowlist (optional, for contributors)
cd formal && lake build && lake env lean scripts/check_axioms.lean

# Run release benchmarks
cargo run --release -p csv-zk-vole --example csv_bench

# Verify shared csv-core parity (with both repos cloned side-by-side)
./scripts/check_parity.sh
```

- [docs/benchmarks.md](docs/benchmarks.md) — Full benchmark methodology & codebase footprint
- [docs/blog-plonky3-vs-lean-csv.md](docs/blog-plonky3-vs-lean-csv.md) — Deep-dive comparison: Plonky3 STARKs vs. Lean 4 PCC + VOLEitH
- [AGENTS.md](AGENTS.md) — Architecture boundaries & parity rules for contributors
