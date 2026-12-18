# CMYK Formal Verification (`formal/`)

Lean 4 proofs, executable lockstep models, and FFI checks against `libcmyk_zk.a`.
See [../docs/historical-ragu-formal-readme.md](../docs/historical-ragu-formal-readme.md) for the archived Ragu/Pasta bridge notes.

## Guarantee → Implementation → Theorem Matrix

| Protocol Guarantee | Production Entry Point | Lean Module / Theorem | Remaining Assumptions | Verification Command |
| :--- | :--- | :--- | :--- | :--- |
| VM ISA & program lockstep | `crates/cmyk-vm` | `Cmyk.Vm`, `Cmyk.Covenants` | None for modeled 6 programs | `cargo test -p cmyk-vm --locked --offline` |
| Wallet `CoinRecord` 209B codec | `crates/cmyk-wallet/src/lib.rs` (`CoinRecord`) | `Cmyk.WalletCore` | Plain-note codec | `cd formal && lake exe cmyk-lean` |
| Earliest eligible candidate in the anchor model | `crates/cmyk-zk/src/bitcoin_anchor.rs` | `Cmyk.Anchor`, `Cmyk.AnchorExec` | The model takes candidate eligibility as input. Version 2 witness decoding, multipart assembly and checkpoint replay are exercised by Rust and live Bitcoin Core tests. | `cd formal && lake build Cmyk` and `./scripts/regtest_gate.sh` |
| Asset registration & supply-cap replay | `crates/cmyk-zk/src/p3/sync/verifier.rs` (`apply_epoch_batch`) | `Cmyk.EpochTransition.applyEpochBatch_preserves_valid`, `Cmyk.IssuerReplay` | Hash binding, FIPS 205 `SLH-DSA-SHA2-128s` & STARK soundness | `cd formal && lake build Cmyk` |
| Plonky3 AIR schema, bus-wiring & polynomial AST soundness | `crates/cmyk-zk/src/p3/symbolic.rs` | `Cmyk.P3AirBridge` (row-0/step/last-row `evalSym` theorems + 64-bit conservation assuming limb/carry bounds + local `SpendVmAir` `Ldi`/`LdCtx`/`RegUpdate`/`Assert`/`Eq`/hash-transition lemmas + a four-row `LdCtx; Ldi; Eq; Assert` refinement theorem + bus name/arity checks) | Full constraints exported for `SpendConservationAir`, `SpendBindingAir`, `SpendImt4Air`, `SpendCustodyAir`; `SpendVmAir` core (`expr_nodes <= 4`) + focused semantic ASTs exported. The four-row theorem assumes decoded selectors and bytecode schedule. A whole-trace theorem deriving those assumptions from the hash-bound VM program and context bus remains open. | `cargo test -p cmyk-zk --locked --offline p3_symbolic_air_bridge` |
| Proof-Carrying Covenants (PCC) | `crates/cmyk-wallet/src/covenant_cert.rs`, `formal/Cmyk/CertChecker.lean` | `Cmyk.CovenantCert` (full 64-bit `exactOut0`/`epochExact` + limb-0 `ownerLimb0Lock`/`stateLimb0Guard`) | Prototype elaborates restricted `.lean` certificates via `cmyk-cert-check` (64 KiB source, `maxHeartbeats 50000`, 10s timeout, 512 MiB process-memory budget, axiom allowlist). macOS memory monitoring samples resident memory every 10 ms; Linux and other Unix targets use process resource limits. Binary `lean4export` + in-process Rust kernel (`nanoda_lib`) remains the planned production swap behind `CovenantCertVerifier`. | `CMYK_REQUIRE_PCC=1 cargo test -p cmyk-wallet --test pcc_covenant` |
| Plonky3 FFI & ML-KEM-768 smoke | `crates/cmyk-zk/src/ffi.rs` (`libcmyk_zk.a`) | `Cmyk.ZkFfi` | Native C/Rust ABI | `cd formal && lake exe cmyk-lean` |

## Commands

```bash
# Pure Lean build
cd formal && lake build

# Rebuild Rust static library and run Lean + FFI checks
cargo build --release --locked --offline -p cmyk-zk
cd formal && lake build && lake exe cmyk-lean
```

The separate [Clean spend pilot](clean-pilot/README.md) checks whole-trace conservation and the binding amount channel using a pinned experimental Lean toolchain.
