import Lean
import Lean.Elab.Frontend

/-!
  Cmyk.CertChecker — Standalone Lean 4 Kernel Verifier for Proof-Carrying Covenants.

  Usage:
    cmyk-cert-check <cert.lean> <expected_ops_str> <expected_policy_str>

  Verifies an untrusted Lean 4 covenant certificate using the real Lean 4 kernel:
  1. Enforces a 64 KiB source size cap, restricts imports strictly to `Cmyk.CovenantCert`,
     and blocks elaborator/meta/shadowing escape keywords (`macro`, `syntax`, `elab`, `run_tac`,
     `set_option`, `namespace`, `attribute`, `instance`, `unsafe`, `axiom`, `#`, etc.).
  2. Injects `set_option maxHeartbeats 50000` after imports to bound elaboration work.
  3. Appends trusted kernel-checked assertions binding `cert : SatisfiesPolicy certOps certPolicy`,
     `encodeOpsString certOps = expected_ops_str`, and `encodePolicyString certPolicy = expected_policy_str`.
  4. Elaborates and kernel-checks via `Lean.Elab.runFrontend`.
  5. Audits the transitive axiom closure of all three check theorems via `Lean.CollectAxioms.collect`,
     rejecting `sorryAx` and any non-standard axiom.
-/

open Lean

private def maxCertBytes : Nat := 65536

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

private def forbiddenTokens : List String :=
  [ "unsafe", "implemented_by", "extern", "native_decide", "run_tac", "partial", "opaque"
  , "axiom", "macro", "syntax", "elab", "run_cmd", "set_option", "namespace"
  , "section", "attribute", "instance", "local", "scoped", "__cmyk_", "#"
  ]

private def validateUntrustedSource (src : String) : Except String (String × String) := do
  if src.utf8ByteSize > maxCertBytes then
    throw s!"covenant certificate exceeds {maxCertBytes} byte limit"
  let mut importLines : List String := []
  let mut bodyLines : List String := []
  let mut seenBody := false
  for line in src.splitOn "\n" do
    let trimmed := line.trimLeft
    if trimmed.startsWith "import " then
      if seenBody then
        throw "import statement not allowed after certificate body"
      if trimmed.trim != "import Cmyk.CovenantCert" then
        throw s!"disallowed import in covenant certificate: {trimmed.trim}"
      importLines := importLines ++ [trimmed.trim]
    else
      if !trimmed.isEmpty then
        seenBody := true
      bodyLines := bodyLines ++ [line]
  for tok in forbiddenTokens do
    if (src.splitOn tok).length > 1 then
      throw s!"forbidden keyword '{tok}' in covenant certificate"
  let imports := if importLines.isEmpty then "import Cmyk.CovenantCert" else String.intercalate "\n" importLines
  pure (imports, String.intercalate "\n" bodyLines)

private def checkAxiomsFor (env : Environment) (decl : Name) : Except String Unit := do
  let (_, st) := (CollectAxioms.collect decl).run env {}
  for ax in st.axioms do
    if !allowedAxioms.contains ax then
      throw s!"disallowed axiom '{ax}' in '{decl}'"
  pure ()

def main (args : List String) : IO UInt32 := do
  let [certPath, expectedOps, expectedPolicy] := args
    | do
      IO.eprintln "usage: cmyk-cert-check <cert.lean> <expected_ops> <expected_policy>"
      return 2
  let src ← IO.FS.readFile certPath
  let (imports, body) ← match validateUntrustedSource src with
    | .error e =>
      IO.eprintln s!"[REJECT] {e}"
      return 1
    | .ok pair => pure pair

  let epilogue :=
    "\n-- Trusted CMYK kernel binding checks\n" ++
    "theorem __cmyk_check_type : Cmyk.CovenantCert.SatisfiesPolicy certOps certPolicy := cert\n" ++
    s!"theorem __cmyk_check_ops : Cmyk.CovenantCert.encodeOpsString certOps = \"{expectedOps}\" := by decide\n" ++
    s!"theorem __cmyk_check_policy : Cmyk.CovenantCert.encodePolicyString certPolicy = \"{expectedPolicy}\" := by decide\n"
  let fullSrc := imports ++ "\nset_option maxHeartbeats 50000\n" ++ body ++ epilogue

  initSearchPath (← findSysroot)
  let (env, ok) ← Elab.runFrontend fullSrc {} certPath `CmykUntrustedCert
  if !ok then
    IO.eprintln "[REJECT] Lean 4 kernel rejected covenant certificate"
    return 1

  for decl in [`__cmyk_check_type, `__cmyk_check_ops, `__cmyk_check_policy] do
    if !env.contains decl then
      IO.eprintln s!"[REJECT] missing kernel check declaration '{decl}'"
      return 1
    match checkAxiomsFor env decl with
    | .error e =>
      IO.eprintln s!"[REJECT] {e}"
      return 1
    | .ok () => pure ()

  IO.println s!"[OK] Lean 4 kernel verified covenant certificate ({expectedPolicy})"
  return 0
