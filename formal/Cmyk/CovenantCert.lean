/-!
  Cmyk.CovenantCert — Proof-Carrying Covenants (PCC) for CMYK `SpendVmAir` bytecode.

  Models the production 9-opcode `SpendVmOp` ISA over `KoalaBear` (`p = 2130706433`)
  with 8 registers (`r7 = 0` pinned) and 21 derived `TxCtx` slots, defines standard
  wallet-understood safety policies (`CovenantPolicy`), and proves kernel-checked
  universal safety theorems (`SatisfiesPolicy`) for covenant templates.

  Policy scope honesty:
  - `exactOut0 (v : Nat)` and `epochExact (e : Nat)` check ALL FOUR 16-bit limbs
    (`slots 4..7` and `slots 12..15`), proving exact 64-bit integer equality.
  - `ownerLimb0Lock` and `stateLimb0Guard` explicitly state that they constrain
    only limb `[0]` (`slot 18` and `slot 19`, 31-bit KoalaBear field elements)
    matching the 21-slot `SpendVmAir` context.
-/

namespace Cmyk.CovenantCert

def KOALA_P : Nat := 2130706433

/-- Production `SpendVmAir` straight-line covenant opcode (1-to-1 with `cmyk_zk::SpendVmOp`). -/
inductive SpendVmOp where
  | nop
  | ldi (dst imm : Nat)
  | ldctx (dst slot : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | eq (dst a b : Nat)
  | iszero (dst a : Nat)
  | assert (a : Nat)
  deriving Repr, DecidableEq

/-- Canonical `(op_word, imm)` encoding matching `cmyk_zk::p3::spend::encode_spend_vm_op`. -/
def encodeOp : SpendVmOp → Nat × Nat
  | .nop => (0, 0)
  | .ldi dst imm => (1 * 512 + dst * 64, imm)
  | .ldctx dst slot => (2 * 512 + dst * 64, slot)
  | .add dst a b => (3 * 512 + dst * 64 + a * 8 + b, 0)
  | .sub dst a b => (4 * 512 + dst * 64 + a * 8 + b, 0)
  | .mul dst a b => (5 * 512 + dst * 64 + a * 8 + b, 0)
  | .eq dst a b => (6 * 512 + dst * 64 + a * 8 + b, 0)
  | .iszero dst a => (7 * 512 + dst * 64 + a * 8, 0)
  | .assert a => (8 * 512 + a * 8, 0)

/-- Canonical `writeReg`: writes `v % KOALA_P` to `dst` when `dst < 7`; `r7` stays `0`. -/
def writeReg (regs : Nat → Nat) (dst v : Nat) : Nat → Nat :=
  fun r => if dst < 7 ∧ r = dst then v % KOALA_P else regs r

/-- Single-step register state update for non-assert `SpendVmOp`s over `KoalaBear`. -/
def stepRegs (op : SpendVmOp) (ctx regs : Nat → Nat) : Nat → Nat :=
  match op with
  | .nop => regs
  | .ldi dst imm => writeReg regs dst imm
  | .ldctx dst slot => writeReg regs dst (ctx slot)
  | .add dst a b => writeReg regs dst (regs a + regs b)
  | .sub dst a b => writeReg regs dst (regs a + KOALA_P - regs b % KOALA_P)
  | .mul dst a b => writeReg regs dst (regs a * regs b)
  | .eq dst a b => writeReg regs dst (if regs a % KOALA_P = regs b % KOALA_P then 1 else 0)
  | .iszero dst a => writeReg regs dst (if regs a % KOALA_P = 0 then 1 else 0)
  | .assert _ => regs

/-- Small-step acceptance semantics of `SpendVmAir` starting from register state `regs`. -/
def execOps : List SpendVmOp → (Nat → Nat) → (Nat → Nat) → Prop
  | [], _, _ => True
  | .assert a :: rest, ctx, regs => regs a = 1 ∧ execOps rest ctx regs
  | op :: rest, ctx, regs => execOps rest ctx (stepRegs op ctx regs)

/-- A `SpendVmOp` program accepts transaction context `ctx` starting from all-zero registers. -/
def spendVmAccepts (ops : List SpendVmOp) (ctx : Nat → Nat) : Prop :=
  execOps ops ctx (fun _ => 0)

/-- Reconstructs a 64-bit integer from 4 consecutive 16-bit limbs starting at `ctx base`. -/
def limbs64 (ctx : Nat → Nat) (base : Nat) : Nat :=
  ctx base + 65536 * ctx (base + 1) + 4294967296 * ctx (base + 2) + 281474976710656 * ctx (base + 3)

/-- Wallet-understood safety policies verified by the Lean 4 kernel before accepting a covenant. -/
inductive CovenantPolicy where
  /-- Requires full 64-bit `out0_val` (all 4 limbs `slots 4..7`) to equal `expectedOut0`. -/
  | exactOut0 (expectedOut0 : Nat)
  /-- Requires full 64-bit `epoch` (all 4 limbs `slots 12..15`) to equal `requiredEpoch`. -/
  | epochExact (requiredEpoch : Nat)
  /-- Requires limb 0 of `out0_owner` (`slot 18`, 31-bit field element) to equal `expectedOwnerLimb0`. -/
  | ownerLimb0Lock (expectedOwnerLimb0 : Nat)
  /-- Requires limb 0 of `in.state` (`slot 19`, 31-bit field element) to equal `requiredStateLimb0`. -/
  | stateLimb0Guard (requiredStateLimb0 : Nat)
  /-- Both sub-policies hold simultaneously. -/
  | both (p1 p2 : CovenantPolicy)
  deriving Repr, DecidableEq

/-- Semantic meaning of a [`CovenantPolicy`] on a canonical `TxCtx`. -/
def policyHolds : CovenantPolicy → (Nat → Nat) → Prop
  | .exactOut0 v, ctx => limbs64 ctx 4 = v
  | .epochExact e, ctx => limbs64 ctx 12 = e
  | .ownerLimb0Lock o, ctx => ctx 18 = o
  | .stateLimb0Guard s, ctx => ctx 19 = s
  | .both p1 p2, ctx => policyHolds p1 ctx ∧ policyHolds p2 ctx

/-- Canonical Proof-Carrying Covenant statement: for ALL canonical `TxCtx` accepted by `ops`,
    `policyHolds policy ctx` is guaranteed. -/
def SatisfiesPolicy (ops : List SpendVmOp) (policy : CovenantPolicy) : Prop :=
  ∀ ctx : Nat → Nat, (∀ i, ctx i < KOALA_P) → spendVmAccepts ops ctx → policyHolds policy ctx

/-- Helper lemma: checking `eq` followed by `assert` proves exact equality of canonical limbs. -/
theorem eq_assert_implies_eq {x y : Nat}
    (hx : x < KOALA_P) (hy : y < KOALA_P)
    (h : (if x % KOALA_P = y % KOALA_P then 1 else 0) % KOALA_P = 1) : x = y := by
  have h0 : 0 % KOALA_P = 0 := by decide
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  by_cases hxy : x = y
  · exact hxy
  · simp [hxy, h0] at h

/-- Extracts the `k`-th 16-bit limb (`k ∈ {0,1,2,3}`) of a `u64`. -/
def u64Limb (v k : Nat) : Nat :=
  (v / (65536 ^ k)) % 65536

theorem u64Limb_lt_koala (v k : Nat) : u64Limb v k < KOALA_P := by
  have h1 : u64Limb v k < 65536 := Nat.mod_lt _ (by decide)
  have hP : KOALA_P = 2130706433 := rfl
  rw [hP]; omega

theorem u64_reconstruct {v : Nat} (hv : v < 18446744073709551616) :
    u64Limb v 0 + 65536 * u64Limb v 1 + 4294967296 * u64Limb v 2 + 281474976710656 * u64Limb v 3 = v := by
  simp only [u64Limb]
  omega

-- ============================================================================
-- Standard Verified Covenant Templates (Full 64-bit & Limb-0 Policies)
-- ============================================================================

/-- 16-op bytecode checking ALL 4 16-bit limbs of `out0_val` (`slots 4..7`). -/
def exactOut0Prog (v : Nat) : List SpendVmOp :=
  [ .ldctx 0 4, .ldi 1 (u64Limb v 0), .eq 2 0 1, .assert 2
  , .ldctx 0 5, .ldi 1 (u64Limb v 1), .eq 2 0 1, .assert 2
  , .ldctx 0 6, .ldi 1 (u64Limb v 2), .eq 2 0 1, .assert 2
  , .ldctx 0 7, .ldi 1 (u64Limb v 3), .eq 2 0 1, .assert 2
  ]

theorem exactOut0Prog_satisfies (v : Nat) (hv : v < 18446744073709551616) :
    SatisfiesPolicy (exactOut0Prog v) (.exactOut0 v) := by
  intro ctx hctx hacc
  simp only [exactOut0Prog, spendVmAccepts, execOps, stepRegs, writeReg, policyHolds, limbs64] at hacc ⊢
  have e0 : ctx 4 = u64Limb v 0 :=
    eq_assert_implies_eq (hctx 4) (u64Limb_lt_koala v 0) (by simpa [Nat.mod_mod] using hacc.1)
  have e1 : ctx 5 = u64Limb v 1 :=
    eq_assert_implies_eq (hctx 5) (u64Limb_lt_koala v 1) (by simpa [Nat.mod_mod] using hacc.2.1)
  have e2 : ctx 6 = u64Limb v 2 :=
    eq_assert_implies_eq (hctx 6) (u64Limb_lt_koala v 2) (by simpa [Nat.mod_mod] using hacc.2.2.1)
  have e3 : ctx 7 = u64Limb v 3 :=
    eq_assert_implies_eq (hctx 7) (u64Limb_lt_koala v 3) (by simpa [Nat.mod_mod] using hacc.2.2.2.1)
  rw [e0, e1, e2, e3]
  exact u64_reconstruct hv

/-- 20-op bytecode checking FULL 64-bit `out0_val` (`slots 4..7`) AND `out0_owner[0]` (`slot 18`). -/
def payout64OwnerLimb0Prog (v expectedOwnerLimb0 : Nat) : List SpendVmOp :=
  exactOut0Prog v ++
  [ .ldctx 3 18
  , .ldi 4 expectedOwnerLimb0
  , .eq 5 3 4
  , .assert 5
  ]

theorem payout64OwnerLimb0Prog_satisfies (v expectedOwnerLimb0 : Nat)
    (hv : v < 18446744073709551616) (ho : expectedOwnerLimb0 < KOALA_P) :
    SatisfiesPolicy (payout64OwnerLimb0Prog v expectedOwnerLimb0)
      (.both (.exactOut0 v) (.ownerLimb0Lock expectedOwnerLimb0)) := by
  intro ctx hctx hacc
  simp only [payout64OwnerLimb0Prog, exactOut0Prog, List.cons_append, List.nil_append,
    spendVmAccepts, execOps, stepRegs, writeReg, policyHolds, limbs64] at hacc ⊢
  constructor
  · have e0 : ctx 4 = u64Limb v 0 :=
      eq_assert_implies_eq (hctx 4) (u64Limb_lt_koala v 0) (by simpa [Nat.mod_mod] using hacc.1)
    have e1 : ctx 5 = u64Limb v 1 :=
      eq_assert_implies_eq (hctx 5) (u64Limb_lt_koala v 1) (by simpa [Nat.mod_mod] using hacc.2.1)
    have e2 : ctx 6 = u64Limb v 2 :=
      eq_assert_implies_eq (hctx 6) (u64Limb_lt_koala v 2) (by simpa [Nat.mod_mod] using hacc.2.2.1)
    have e3 : ctx 7 = u64Limb v 3 :=
      eq_assert_implies_eq (hctx 7) (u64Limb_lt_koala v 3) (by simpa [Nat.mod_mod] using hacc.2.2.2.1)
    rw [e0, e1, e2, e3]
    exact u64_reconstruct hv
  · exact eq_assert_implies_eq (hctx 18) ho (by simpa [Nat.mod_mod] using hacc.2.2.2.2.1)

/-- 16-op bytecode checking ALL 4 16-bit limbs of `epoch` (`slots 12..15`). -/
def epochExactProg (e : Nat) : List SpendVmOp :=
  [ .ldctx 0 12, .ldi 1 (u64Limb e 0), .eq 2 0 1, .assert 2
  , .ldctx 0 13, .ldi 1 (u64Limb e 1), .eq 2 0 1, .assert 2
  , .ldctx 0 14, .ldi 1 (u64Limb e 2), .eq 2 0 1, .assert 2
  , .ldctx 0 15, .ldi 1 (u64Limb e 3), .eq 2 0 1, .assert 2
  ]

theorem epochExactProg_satisfies (e : Nat) (he : e < 18446744073709551616) :
    SatisfiesPolicy (epochExactProg e) (.epochExact e) := by
  intro ctx hctx hacc
  simp only [epochExactProg, spendVmAccepts, execOps, stepRegs, writeReg, policyHolds, limbs64] at hacc ⊢
  have e0 : ctx 12 = u64Limb e 0 :=
    eq_assert_implies_eq (hctx 12) (u64Limb_lt_koala e 0) (by simpa [Nat.mod_mod] using hacc.1)
  have e1 : ctx 13 = u64Limb e 1 :=
    eq_assert_implies_eq (hctx 13) (u64Limb_lt_koala e 1) (by simpa [Nat.mod_mod] using hacc.2.1)
  have e2 : ctx 14 = u64Limb e 2 :=
    eq_assert_implies_eq (hctx 14) (u64Limb_lt_koala e 2) (by simpa [Nat.mod_mod] using hacc.2.2.1)
  have e3 : ctx 15 = u64Limb e 3 :=
    eq_assert_implies_eq (hctx 15) (u64Limb_lt_koala e 3) (by simpa [Nat.mod_mod] using hacc.2.2.2.1)
  rw [e0, e1, e2, e3]
  exact u64_reconstruct he

/-- 4-op bytecode locking `in.state[0]` (`slot 19`) to `requiredStateLimb0`. -/
def stateLimb0GuardProg (requiredStateLimb0 : Nat) : List SpendVmOp :=
  [ .ldctx 0 19
  , .ldi 1 requiredStateLimb0
  , .eq 2 0 1
  , .assert 2
  ]

theorem stateLimb0GuardProg_satisfies (requiredStateLimb0 : Nat) (hs : requiredStateLimb0 < KOALA_P) :
    SatisfiesPolicy (stateLimb0GuardProg requiredStateLimb0) (.stateLimb0Guard requiredStateLimb0) := by
  intro ctx hctx hacc
  simp only [stateLimb0GuardProg, spendVmAccepts, execOps, stepRegs, writeReg, policyHolds] at hacc ⊢
  exact eq_assert_implies_eq (hctx 19) hs (by simpa [Nat.mod_mod] using hacc.1)

/-- Canonical string encoding of `List SpendVmOp` as comma-separated `word:imm` pairs for cross-ABI checking. -/
def encodeOpsString (ops : List SpendVmOp) : String :=
  String.intercalate "," (ops.map fun op =>
    let (w, imm) := encodeOp op
    s!"{w}:{imm}")

/-- Canonical string encoding of `CovenantPolicy` for cross-ABI checking. -/
def encodePolicyString : CovenantPolicy → String
  | .exactOut0 v => s!"exactOut0({v})"
  | .epochExact e => s!"epochExact({e})"
  | .ownerLimb0Lock o => s!"ownerLimb0Lock({o})"
  | .stateLimb0Guard s => s!"stateLimb0Guard({s})"
  | .both p1 p2 => s!"both({encodePolicyString p1},{encodePolicyString p2})"

end Cmyk.CovenantCert
