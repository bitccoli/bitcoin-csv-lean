# bitcoin-csv-lean

> **Status: Research Prototype / Unaudited.** Built to compare a **Lean 4 Proof-Carrying Covenants (PCC) + VOLEitH** engine against a pure-Rust **Plonky3 STARK** engine ([`bitcoin-csv-plonky3`](../bitcoin-csv-plonky3)) over an identical Bitcoin Client-Side Validation (CSV) core (`crates/csv-core`). Do not use in production.

## Architecture

```text
  Bitcoin L1 (OP_RETURN / Taproot Anchor + Reorg Cache)
  SLH-DSA-SHA2-128s Issuer Custody  ·  Optional ML-KEM-768 Openings  ·  HTTP DA
  ─────────────────────────────────────────────────────────────────────────────
  crates/csv-core  (byte-for-byte identical with bitcoin-csv-plonky3)
  ─────────────────────────────────────────────────────────────────────────────
  crates/csv-pcc           In-process Lean 4 kernel (nanoda_lib) PCC verifier
  crates/csv-zk-vole       LowMC-256 + QuickSilver VOLEitH shielded spend (~92 KB)
  formal/                  Lean 4.14.0 protocol specs & exported .ndjson.gz certs
```

- **Zero `lean` / `lake` binary required at runtime:** Recipients verify exported `lean4export` NDJSON covenant certificates in-process via `nanoda_lib` (~267 ms cold, ~1.3 ms cached).
- **Zero Plonky3 / zero custom VM:** Programmable covenants are proved directly in Lean 4; VOLEitH proves only the private shielded witness (note commitments, depth-8 Merkle membership, nullifier, 64-bit conservation).

## Quickstart

```bash
# Run all Rust tests (including nanoda_lib PCC + VOLEitH + DA end-to-end)
cargo test --workspace

# Verify Lean 4 formal proofs & axiom allowlist (optional, for contributors)
cd formal && lake build && lake env lean scripts/check_axioms.lean

# Run release benchmarks
cargo run --release -p csv-zk-vole --example csv_bench

# Verify shared csv-core parity with bitcoin-csv-plonky3
./scripts/check_parity.sh
```

See [docs/benchmarks.md](docs/benchmarks.md) for full benchmark results and [docs/blog-plonky3-vs-lean-csv.md](docs/blog-plonky3-vs-lean-csv.md) for the architectural comparison.
