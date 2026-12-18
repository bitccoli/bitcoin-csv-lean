# `formal/` Boundary Rules

1. **Keep proof targets pure:** Formal theorems must not import `ZkFfi` or runtime C shims. Keep `Cmyk` pure proofs separate from FFI/demo executables.
2. **Axiom discipline:** Exported theorems may rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Never introduce `sorry` or `axiom` in cited theorems.
3. **FFI freshness:** Always run `cargo build --release --locked --offline -p cmyk-zk` before `lake exe cmyk-lean` so `libcmyk_zk.a` matches the current commit.
4. **Honest reporting:** Distinguish pure kernel-checked theorems, executable lockstep tests, and FFI smoke checks in every report.
