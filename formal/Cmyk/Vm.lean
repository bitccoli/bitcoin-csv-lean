/-
  Cmyk.Vm — Small-Step `cmyk-vm` Bytecode Interpreter & Field Arithmetic Soundness.
  Mirrors `crates/cmyk-vm/src/{isa.rs, ctx.rs, vm.rs}` and `crates/cmyk-vm/programs/*.asm`.

  Addresses review findings 4 and 5:
  - Provides a direct small-step semantics (`stepInstr`, `execFrom`, `VmAccepts`) for
    the `cmyk-vm` register machine (`r0..r6` writable, `r7` hardwired zero, `F_p` arithmetic,
    128-bit `LE`, boolean-checked `OR`/`SEL`, `H2`/`H3`, and `ASSERT`).
  - Encodes all 6 standard `.asm` templates verbatim (`offerProg`, `offerV2Prog`,
    `htlcProg`, `royaltyProg`, `partialOfferProg`, `streamV2Prog`).
  - Proves exact field-to-`Nat` arithmetic soundness lemmas (`fpLe128_sound`,
    `mul_u64_lt_two128`, `fpSub_eq_nat`, `fpAdd_eq_nat`) so `Cmyk.Covenants` derives
    payout safety and exact `Nat` rate bounds directly from `VmAccepts`.
-/

import Cmyk.Field

namespace Cmyk.Vm

/-- Note fields visible in a transaction context. -/
structure CoinFields where
  value       : Nat
  asset       : Nat
  owner       : Nat
  state       : Nat
  contract    : Nat
  params_hash : Nat

def zeroCoin : CoinFields :=
  { value := 0, asset := 0, owner := 0, state := 0, contract := 0, params_hash := 0 }

def CoinFields.canonical (c : CoinFields) : Prop :=
  c.value < PASTA_P ∧ c.asset < PASTA_P ∧ c.owner < PASTA_P ∧
  c.state < PASTA_P ∧ c.contract < PASTA_P ∧ c.params_hash < PASTA_P

/-- Per-input VM context (`crates/cmyk-vm/src/ctx.rs`).
    Note: `out2.*` slots (`22..=26`, `31`) are reserved and rejected by `Ins::validate`
    (Finding 6); every standard template operates solely on `self`, `p0..p5`, `out0`, `out1`. -/
structure TxCtx where
  epoch : Nat
  self  : CoinFields
  p0    : Nat
  p1    : Nat
  p2    : Nat
  p3    : Nat
  p4    : Nat
  p5    : Nat
  out0  : CoinFields
  out1  : CoinFields

def TxCtx.canonical (ctx : TxCtx) : Prop :=
  ctx.epoch < PASTA_P ∧
  ctx.self.canonical ∧
  ctx.p0 < PASTA_P ∧ ctx.p1 < PASTA_P ∧ ctx.p2 < PASTA_P ∧
  ctx.p3 < PASTA_P ∧ ctx.p4 < PASTA_P ∧ ctx.p5 < PASTA_P ∧
  ctx.out0.canonical ∧ ctx.out1.canonical

/-- Context slot enum mirroring valid slots in `crates/cmyk-vm/src/ctx.rs`.
    Reserved `out2.*` slots (`22..=26`, `31`) are intentionally unrepresentable (Finding 6). -/
inductive Slot where
  | epoch | selfVal | selfAsset | selfOwner | selfState | createdEpoch
  | p0 | p1 | p2 | p3 | p4 | p5
  | out0Val | out0Asset | out0Owner | out0State | out0Contract
  | out1Val | out1Asset | out1Owner | out1State | out1Contract
  | selfContract | selfParams | out0Params | out1Params

/-- Exact numeric slot index in `crates/cmyk-vm/src/ctx.rs`. -/
def Slot.toNat : Slot → Nat
  | .epoch => 0 | .selfVal => 1 | .selfAsset => 2 | .selfOwner => 3
  | .selfState => 4 | .createdEpoch => 5
  | .p0 => 6 | .p1 => 7 | .p2 => 8 | .p3 => 9 | .p4 => 10 | .p5 => 11
  | .out0Val => 12 | .out0Asset => 13 | .out0Owner => 14 | .out0State => 15 | .out0Contract => 16
  | .out1Val => 17 | .out1Asset => 18 | .out1Owner => 19 | .out1State => 20 | .out1Contract => 21
  | .selfContract => 27 | .selfParams => 28 | .out0Params => 29 | .out1Params => 30

/-- Context slot lookup (O(1) inductive dispatch). -/
def ctxSlot (ctx : TxCtx) : Slot → Nat
  | .epoch        => ctx.epoch % PASTA_P
  | .selfVal      => ctx.self.value % PASTA_P
  | .selfAsset    => ctx.self.asset % PASTA_P
  | .selfOwner    => ctx.self.owner % PASTA_P
  | .selfState    => ctx.self.state % PASTA_P
  | .createdEpoch => 0
  | .p0           => ctx.p0 % PASTA_P
  | .p1           => ctx.p1 % PASTA_P
  | .p2           => ctx.p2 % PASTA_P
  | .p3           => ctx.p3 % PASTA_P
  | .p4           => ctx.p4 % PASTA_P
  | .p5           => ctx.p5 % PASTA_P
  | .out0Val      => ctx.out0.value % PASTA_P
  | .out0Asset    => ctx.out0.asset % PASTA_P
  | .out0Owner    => ctx.out0.owner % PASTA_P
  | .out0State    => ctx.out0.state % PASTA_P
  | .out0Contract => ctx.out0.contract % PASTA_P
  | .out1Val      => ctx.out1.value % PASTA_P
  | .out1Asset    => ctx.out1.asset % PASTA_P
  | .out1Owner    => ctx.out1.owner % PASTA_P
  | .out1State    => ctx.out1.state % PASTA_P
  | .out1Contract => ctx.out1.contract % PASTA_P
  | .selfContract => ctx.self.contract % PASTA_P
  | .selfParams   => ctx.self.params_hash % PASTA_P
  | .out0Params   => ctx.out0.params_hash % PASTA_P
  | .out1Params   => ctx.out1.params_hash % PASTA_P

/-- Witness slot index (`w0..w7`). -/
inductive WitSlot where
  | w0 | w1 | w2 | w3 | w4 | w5 | w6 | w7

/-- 8-slot witness array (`w0..w7`). -/
structure Wit where
  w0 : Nat
  w1 : Nat
  w2 : Nat := 0
  w3 : Nat := 0
  w4 : Nat := 0
  w5 : Nat := 0
  w6 : Nat := 0
  w7 : Nat := 0

def witSlot (w : Wit) : WitSlot → Nat
  | .w0 => w.w0 % PASTA_P
  | .w1 => w.w1 % PASTA_P
  | .w2 => w.w2 % PASTA_P
  | .w3 => w.w3 % PASTA_P
  | .w4 => w.w4 % PASTA_P
  | .w5 => w.w5 % PASTA_P
  | .w6 => w.w6 % PASTA_P
  | .w7 => w.w7 % PASTA_P

/-- Register identifier (`r0..r6` writable, `r7` hardwired zero). -/
inductive Reg where
  | r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7

/-- 7 writable registers `r0..r6`; `r7` always reads as `0`. -/
structure Regs where
  r0 : Nat := 0
  r1 : Nat := 0
  r2 : Nat := 0
  r3 : Nat := 0
  r4 : Nat := 0
  r5 : Nat := 0
  r6 : Nat := 0

def Regs.get : Regs → Reg → Nat
  | ⟨r0, _, _, _, _, _, _⟩, .r0 => r0
  | ⟨_, r1, _, _, _, _, _⟩, .r1 => r1
  | ⟨_, _, r2, _, _, _, _⟩, .r2 => r2
  | ⟨_, _, _, r3, _, _, _⟩, .r3 => r3
  | ⟨_, _, _, _, r4, _, _⟩, .r4 => r4
  | ⟨_, _, _, _, _, r5, _⟩, .r5 => r5
  | ⟨_, _, _, _, _, _, r6⟩, .r6 => r6
  | _,                      .r7 => 0

def Regs.set : Regs → Reg → Nat → Regs
  | ⟨_, r1, r2, r3, r4, r5, r6⟩, .r0, v => ⟨v % PASTA_P, r1, r2, r3, r4, r5, r6⟩
  | ⟨r0, _, r2, r3, r4, r5, r6⟩, .r1, v => ⟨r0, v % PASTA_P, r2, r3, r4, r5, r6⟩
  | ⟨r0, r1, _, r3, r4, r5, r6⟩, .r2, v => ⟨r0, r1, v % PASTA_P, r3, r4, r5, r6⟩
  | ⟨r0, r1, r2, _, r4, r5, r6⟩, .r3, v => ⟨r0, r1, r2, v % PASTA_P, r4, r5, r6⟩
  | ⟨r0, r1, r2, r3, _, r5, r6⟩, .r4, v => ⟨r0, r1, r2, r3, v % PASTA_P, r5, r6⟩
  | ⟨r0, r1, r2, r3, r4, _, r6⟩, .r5, v => ⟨r0, r1, r2, r3, r4, v % PASTA_P, r6⟩
  | ⟨r0, r1, r2, r3, r4, r5, _⟩, .r6, v => ⟨r0, r1, r2, r3, r4, r5, v % PASTA_P⟩
  | r,                           .r7, _ => r

/-- `cmyk-vm` instruction set (`crates/cmyk-vm/src/isa.rs`). -/
inductive Instr where
  | nop
  | ldc (dst : Reg) (idx : Slot)
  | ldw (dst : Reg) (idx : WitSlot)
  | ldi (dst : Reg) (imm : Nat)
  | add (dst a b : Reg)
  | sub (dst a b : Reg)
  | mul (dst a b : Reg)
  | eq  (dst a b : Reg)
  | le  (dst a b : Reg)
  | iszero (dst a : Reg)
  | or  (dst a b : Reg)
  | sel (dst t f cond : Reg)
  | h2  (dst a b : Reg)
  | h3  (dst a b c : Reg)
  | assert (a : Reg)

/-- Field arithmetic helpers (all results reduced mod `PASTA_P`). -/
def fpAdd (a b : Nat) : Nat := (a + b) % PASTA_P
def fpSub (a b : Nat) : Nat := (a + PASTA_P - b % PASTA_P) % PASTA_P
def fpMul (a b : Nat) : Nat := (a * b) % PASTA_P
def fpEq (a b : Nat) : Nat := if a % PASTA_P == b % PASTA_P then 1 else 0
def fpIsZero (a : Nat) : Nat := if a % PASTA_P == 0 then 1 else 0
def fpLe128 (a b : Nat) : Nat :=
  if (b % PASTA_P + PASTA_P - a % PASTA_P) % PASTA_P < TWO_128 then 1 else 0

/-- Single-instruction small-step semantics mirroring `crates/cmyk-vm/src/vm.rs`:
    - `LE` rejects operands `≥ 2^128` (`le_refuses_wrapped_operands`).
    - `OR` and `SEL` reject non-boolean condition operands (`boolean_ops_refuse_non_booleans`).
    - `ASSERT` succeeds iff its operand equals `1`. -/
def stepInstr
    (H2 : Nat → Nat → Nat)
    (H3 : Nat → Nat → Nat → Nat)
    (ctx : TxCtx) (wit : Wit) (r : Regs) : Instr → Option Regs
  | .nop => some r
  | .ldc dst idx => some (r.set dst (ctxSlot ctx idx))
  | .ldw dst idx => some (r.set dst (witSlot wit idx))
  | .ldi dst imm => some (r.set dst imm)
  | .add dst a b => some (r.set dst (fpAdd (r.get a) (r.get b)))
  | .sub dst a b => some (r.set dst (fpSub (r.get a) (r.get b)))
  | .mul dst a b => some (r.set dst (fpMul (r.get a) (r.get b)))
  | .eq  dst a b => some (r.set dst (fpEq (r.get a) (r.get b)))
  | .le  dst a b =>
      let va := r.get a
      let vb := r.get b
      if va < TWO_128 && vb < TWO_128 then
        some (r.set dst (fpLe128 va vb))
      else none
  | .iszero dst a => some (r.set dst (fpIsZero (r.get a)))
  | .or dst a b =>
      let va := r.get a
      let vb := r.get b
      if (va == 0 || va == 1) && (vb == 0 || vb == 1) then
        some (r.set dst (if va == 1 || vb == 1 then 1 else 0))
      else none
  | .sel dst t f cond =>
      let vc := r.get cond
      if vc == 0 then some (r.set dst (r.get f))
      else if vc == 1 then some (r.set dst (r.get t))
      else none
  | .h2 dst a b => some (r.set dst (H2 (r.get a) (r.get b) % PASTA_P))
  | .h3 dst a b c => some (r.set dst (H3 (r.get a) (r.get b) (r.get c) % PASTA_P))
  | .assert a => if r.get a == 1 then some r else none

/-- Execute a straight-line program from an initial register state. -/
def execFrom
    (H2 : Nat → Nat → Nat)
    (H3 : Nat → Nat → Nat → Nat)
    (ctx : TxCtx) (wit : Wit) (r : Regs) : List Instr → Option Regs
  | [] => some r
  | i :: rest =>
      Option.bind (stepInstr H2 H3 ctx wit r i) (fun r' => execFrom H2 H3 ctx wit r' rest)

/-- A program is accepted by `cmyk-vm` on `(ctx, wit)` iff execution succeeds. -/
def VmAccepts
    (H2 : Nat → Nat → Nat)
    (H3 : Nat → Nat → Nat → Nat)
    (prog : List Instr) (ctx : TxCtx) (wit : Wit) : Prop :=
  ∃ r_final, execFrom H2 H3 ctx wit ⟨0, 0, 0, 0, 0, 0, 0⟩ prog = some r_final

-- ============================================================================
-- Head-Peeling Execution Lemmas (O(1) per instruction, never enter lambdas)
-- ============================================================================

theorem bind_some_val {α β : Type} (x : α) (f : α → Option β) :
    Option.bind (some x) f = f x := rfl

theorem bind_none_val {α β : Type} (f : α → Option β) :
    Option.bind none f = none := rfl

theorem bind_ite_none {α β : Type} (c : Bool) (x : α) (f : α → Option β) :
    Option.bind (if c = true then some x else none) f =
    (if c = true then f x else none) := by
  cases c <;> rfl

theorem ite_none_eq_some {α : Type} {c : Bool} {x : Option α} {y : α}
    (h : (if c = true then x else none) = some y) : c = true ∧ x = some y := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => simp at h

section HeadExec
variable {H2 : Nat → Nat → Nat} {H3 : Nat → Nat → Nat → Nat}
variable {ctx : TxCtx} {wit : Wit} {r rf : Regs} {rest : List Instr}

theorem exec_ldc_eq {dst : Reg} {idx : Slot} :
    execFrom H2 H3 ctx wit r (.ldc dst idx :: rest) =
    execFrom H2 H3 ctx wit (r.set dst (ctxSlot ctx idx)) rest := rfl

theorem exec_ldw_eq {dst : Reg} {idx : WitSlot} :
    execFrom H2 H3 ctx wit r (.ldw dst idx :: rest) =
    execFrom H2 H3 ctx wit (r.set dst (witSlot wit idx)) rest := rfl

theorem exec_add_eq {dst a b : Reg} :
    execFrom H2 H3 ctx wit r (.add dst a b :: rest) =
    execFrom H2 H3 ctx wit (r.set dst (fpAdd (r.get a) (r.get b))) rest := rfl

theorem exec_sub_eq {dst a b : Reg} :
    execFrom H2 H3 ctx wit r (.sub dst a b :: rest) =
    execFrom H2 H3 ctx wit (r.set dst (fpSub (r.get a) (r.get b))) rest := rfl

theorem exec_mul_eq {dst a b : Reg} :
    execFrom H2 H3 ctx wit r (.mul dst a b :: rest) =
    execFrom H2 H3 ctx wit (r.set dst (fpMul (r.get a) (r.get b))) rest := rfl

theorem exec_eq_eq {dst a b : Reg} :
    execFrom H2 H3 ctx wit r (.eq dst a b :: rest) =
    execFrom H2 H3 ctx wit (r.set dst (fpEq (r.get a) (r.get b))) rest := rfl

theorem exec_iszero_eq {dst a : Reg} :
    execFrom H2 H3 ctx wit r (.iszero dst a :: rest) =
    execFrom H2 H3 ctx wit (r.set dst (fpIsZero (r.get a))) rest := rfl

theorem exec_h2_eq {dst a b : Reg} :
    execFrom H2 H3 ctx wit r (.h2 dst a b :: rest) =
    execFrom H2 H3 ctx wit (r.set dst (H2 (r.get a) (r.get b) % PASTA_P)) rest := rfl

theorem exec_h3_eq {dst a b c : Reg} :
    execFrom H2 H3 ctx wit r (.h3 dst a b c :: rest) =
    execFrom H2 H3 ctx wit (r.set dst (H3 (r.get a) (r.get b) (r.get c) % PASTA_P)) rest := rfl

theorem exec_le {dst a b : Reg}
    (h : execFrom H2 H3 ctx wit r (.le dst a b :: rest) = some rf) :
    (r.get a < TWO_128 ∧ r.get b < TWO_128) ∧
    execFrom H2 H3 ctx wit (r.set dst (fpLe128 (r.get a) (r.get b))) rest = some rf := by
  unfold execFrom stepInstr at h
  dsimp only at h
  rw [bind_ite_none] at h
  have ⟨hc, hrest⟩ := ite_none_eq_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc, hrest⟩

theorem exec_or {dst a b : Reg}
    (h : execFrom H2 H3 ctx wit r (.or dst a b :: rest) = some rf) :
    execFrom H2 H3 ctx wit (r.set dst (if (r.get a == 1 || r.get b == 1) = true then 1 else 0)) rest = some rf := by
  unfold execFrom stepInstr at h
  dsimp only at h
  rw [bind_ite_none] at h
  exact (ite_none_eq_some h).2

theorem exec_sel_0 {dst t f cond : Reg}
    (h : execFrom H2 H3 ctx wit r (.sel dst t f cond :: rest) = some rf)
    (hc : r.get cond = 0) :
    execFrom H2 H3 ctx wit (r.set dst (r.get f)) rest = some rf := by
  unfold execFrom stepInstr at h
  dsimp only at h
  rw [hc] at h
  exact h

theorem exec_sel_1 {dst t f cond : Reg}
    (h : execFrom H2 H3 ctx wit r (.sel dst t f cond :: rest) = some rf)
    (hc : r.get cond = 1) :
    execFrom H2 H3 ctx wit (r.set dst (r.get t)) rest = some rf := by
  unfold execFrom stepInstr at h
  dsimp only at h
  rw [hc] at h
  exact h

theorem exec_sel_bad {dst t f cond : Reg}
    (h : execFrom H2 H3 ctx wit r (.sel dst t f cond :: rest) = some rf)
    (hc0 : r.get cond ≠ 0) (hc1 : r.get cond ≠ 1) :
    False := by
  unfold execFrom stepInstr at h
  dsimp only at h
  have hf0 : (r.get cond == 0) = false := beq_false_of_ne hc0
  have hf1 : (r.get cond == 1) = false := beq_false_of_ne hc1
  simp only [hf0, hf1, Bool.false_eq_true, ite_false, bind_none_val] at h
  cases h

theorem exec_assert {a : Reg}
    (h : execFrom H2 H3 ctx wit r (.assert a :: rest) = some rf) :
    r.get a = 1 ∧ execFrom H2 H3 ctx wit r rest = some rf := by
  unfold execFrom stepInstr at h
  dsimp only at h
  rw [bind_ite_none] at h
  have ⟨hc, hrest⟩ := ite_none_eq_some h
  exact ⟨beq_iff_eq.mp hc, hrest⟩

end HeadExec

-- Prevent elaborator/rw/simp from unfolding `execFrom` when stepping via `exec_*_eq`.
attribute [irreducible] execFrom

-- ============================================================================
-- Field-Level Arithmetic & LE Soundness Lemmas (Finding 4)
-- ============================================================================

/-- Boolean values (`0` or `1`) have product `1` in `F_p` iff both are `1`. -/
theorem fpMul_bool_eq_one {a b : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hmul : (a * b) % PASTA_P = 1) : a = 1 ∧ b = 1 := by
  have hp : 1 < PASTA_P := one_lt_pasta_p
  cases ha with
  | inl ha0 => subst ha0; simp at hmul
  | inr ha1 =>
    cases hb with
    | inl hb0 => subst hb0; simp at hmul
    | inr hb1 => exact ⟨ha1, hb1⟩

theorem fpMul_bool_closed {a b : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    fpMul a b = 0 ∨ fpMul a b = 1 := by
  have hp : 1 < PASTA_P := one_lt_pasta_p
  cases ha with
  | inl h => subst h; left; simp [fpMul]
  | inr h =>
    subst h
    cases hb with
    | inl h2 => subst h2; left; simp [fpMul]
    | inr h2 => subst h2; right; simp [fpMul, Nat.mod_eq_of_lt hp]

theorem fpEq_bool (a b : Nat) : fpEq a b = 0 ∨ fpEq a b = 1 := by
  unfold fpEq; split <;> simp

theorem fpIsZero_bool (a : Nat) : fpIsZero a = 0 ∨ fpIsZero a = 1 := by
  unfold fpIsZero; split <;> simp

theorem fpLe128_bool (a b : Nat) : fpLe128 a b = 0 ∨ fpLe128 a b = 1 := by
  unfold fpLe128; split <;> simp

theorem mod_bool {a : Nat} (ha : a = 0 ∨ a = 1) : a % PASTA_P = a := by
  have hp : 1 < PASTA_P := one_lt_pasta_p
  cases ha with
  | inl h => subst h; simp
  | inr h => subst h; exact Nat.mod_eq_of_lt hp

/-- For canonical `a, b < 2^128`, `fpLe128 a b = 1` implies exact `a ≤ b`. -/
theorem fpLe128_sound {a b : Nat}
    (ha : a < TWO_128) (hb : b < TWO_128)
    (hle : fpLe128 a b = 1) : a ≤ b := by
  have h128p : TWO_128 < PASTA_P := two128_lt_pasta_p
  have h2p : 2 * TWO_128 < PASTA_P := two_mul_two128_lt_pasta_p
  simp only [fpLe128, Nat.mod_eq_of_lt (Nat.lt_trans ha h128p),
             Nat.mod_eq_of_lt (Nat.lt_trans hb h128p)] at hle
  have hcond : (b + PASTA_P - a) % PASTA_P < TWO_128 := by
    by_cases hc : (b + PASTA_P - a) % PASTA_P < TWO_128
    · exact hc
    · simp [hc] at hle
  apply Classical.byContradiction
  intro hnot
  have hgt : b < a := Nat.lt_of_not_le hnot
  have hlt_p : b + PASTA_P - a < PASTA_P := by omega
  rw [Nat.mod_eq_of_lt hlt_p] at hcond
  omega

/-- Product of two `< 2^64` values is strictly `< 2^128` (no wrap in `F_p` or `LE`). -/
theorem mul_u64_lt_two128 {x y : Nat} (hx : x < TWO_64) (hy : y < TWO_64) :
    x * y < TWO_128 := by
  have hsq : TWO_64 * TWO_64 = TWO_128 := two64_mul_two64_eq_two128
  have h1 : x * y < TWO_64 * TWO_64 := by
    have hx_le : x + 1 ≤ TWO_64 := hx
    have hy_le : y + 1 ≤ TWO_64 := hy
    have hmul : (x + 1) * (y + 1) ≤ TWO_64 * TWO_64 := Nat.mul_le_mul hx_le hy_le
    have hexp : (x + 1) * (y + 1) = x * y + x + y + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  omega

/-- `fpSub a b` with `b ≤ a < PASTA_P` equals exact `a - b`. -/
theorem fpSub_eq_nat {a b : Nat} (ha : a < PASTA_P) (hle : b ≤ a) :
    fpSub a b = a - b := by
  have hb : b < PASTA_P := Nat.lt_of_le_of_lt hle ha
  simp only [fpSub, Nat.mod_eq_of_lt hb]
  have h1 : a + PASTA_P - b = (a - b) + PASTA_P := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `fpAdd a b` with `a + b < PASTA_P` equals exact `a + b`. -/
theorem fpAdd_eq_nat {a b : Nat} (h : a + b < PASTA_P) :
    fpAdd a b = a + b := by
  simp only [fpAdd, Nat.mod_eq_of_lt h]

theorem fpEq_eq_one_imp {a b : Nat} (ha : a < PASTA_P) (hb : b < PASTA_P)
    (heq : fpEq a b = 1) : a = b := by
  simp only [fpEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
  by_cases h : a = b
  · exact h
  · simp [beq_false_of_ne h] at heq

theorem fpIsZero_eq_one_imp {a : Nat} (ha : a < PASTA_P)
    (hz : fpIsZero a = 1) : a = 0 := by
  simp only [fpIsZero, Nat.mod_eq_of_lt ha] at hz
  by_cases h : a = 0
  · exact h
  · simp [beq_false_of_ne h] at hz

-- ============================================================================
-- Exact Bytecode Programs (Verbatim from `crates/cmyk-vm/programs/*.asm`)
-- ============================================================================

/-- `crates/cmyk-vm/programs/offer.asm` (15 instructions). -/
def offerProg : List Instr := [
  .ldc .r0 .out0Owner,
  .ldc .r1 .p0,
  .eq  .r0 .r0 .r1,
  .ldc .r1 .out0Asset,
  .ldc .r2 .p1,
  .eq  .r1 .r1 .r2,
  .mul .r0 .r0 .r1,
  .ldc .r1 .p2,
  .ldc .r2 .out0Val,
  .le  .r1 .r1 .r2,
  .mul .r0 .r0 .r1,
  .ldc .r1 .out0Contract,
  .iszero .r1 .r1,
  .mul .r0 .r0 .r1,
  .assert .r0
]

/-- `crates/cmyk-vm/programs/offer_v2.asm` (19 instructions). -/
def offerV2Prog : List Instr := [
  .ldc .r0 .p3,
  .ldc .r1 .out0Owner,
  .ldc .r2 .out1Owner,
  .sel .r1 .r2 .r1 .r0,
  .ldc .r2 .p0,
  .eq  .r1 .r1 .r2,
  .ldc .r2 .out0Asset,
  .ldc .r3 .out1Asset,
  .sel .r2 .r3 .r2 .r0,
  .ldc .r3 .p1,
  .eq  .r2 .r2 .r3,
  .mul .r1 .r1 .r2,
  .ldc .r2 .out0Val,
  .ldc .r3 .out1Val,
  .sel .r2 .r3 .r2 .r0,
  .ldc .r3 .p2,
  .le  .r2 .r3 .r2,
  .mul .r1 .r1 .r2,
  .ldc .r2 .out0Contract,
  .ldc .r3 .out1Contract,
  .sel .r2 .r3 .r2 .r0,
  .iszero .r2 .r2,
  .mul .r1 .r1 .r2,
  .assert .r1
]

/-- `crates/cmyk-vm/programs/htlc.asm` (27 instructions). -/
def htlcProg : List Instr := [
  .ldw .r0 .w0,
  .ldw .r1 .w1,
  .h2  .r1 .r1 .r7,
  .ldc .r2 .p0,
  .eq  .r1 .r1 .r2,
  .ldc .r2 .p1,
  .ldc .r3 .epoch,
  .le  .r2 .r2 .r3,
  .sel .r1 .r1 .r2 .r0,
  .ldc .r2 .p2,
  .ldc .r3 .p3,
  .sel .r2 .r2 .r3 .r0,
  .ldc .r3 .out0Owner,
  .eq  .r2 .r2 .r3,
  .mul .r1 .r1 .r2,
  .ldc .r2 .out0Val,
  .ldc .r3 .selfVal,
  .eq  .r2 .r2 .r3,
  .mul .r1 .r1 .r2,
  .ldc .r2 .out0Asset,
  .ldc .r3 .selfAsset,
  .eq  .r2 .r2 .r3,
  .mul .r1 .r1 .r2,
  .ldc .r2 .out0Contract,
  .iszero .r2 .r2,
  .mul .r1 .r1 .r2,
  .assert .r1
]

/-- `crates/cmyk-vm/programs/royalty.asm` (31 instructions). -/
def royaltyProg : List Instr := [
  .ldc .r0 .out0Contract,
  .ldc .r1 .selfContract,
  .eq  .r0 .r0 .r1,
  .ldc .r1 .out0Params,
  .ldc .r2 .selfParams,
  .eq  .r1 .r1 .r2,
  .mul .r0 .r0 .r1,
  .ldc .r1 .out0Asset,
  .ldc .r2 .selfAsset,
  .eq  .r1 .r1 .r2,
  .mul .r0 .r0 .r1,
  .ldc .r1 .out0Val,
  .ldc .r2 .selfVal,
  .eq  .r1 .r1 .r2,
  .mul .r0 .r0 .r1,
  .ldc .r1 .out1Owner,
  .ldc .r2 .p0,
  .eq  .r1 .r1 .r2,
  .mul .r0 .r0 .r1,
  .ldc .r1 .out1Asset,
  .ldc .r2 .p2,
  .eq  .r1 .r1 .r2,
  .mul .r0 .r0 .r1,
  .ldc .r1 .p1,
  .ldc .r2 .out1Val,
  .le  .r1 .r1 .r2,
  .mul .r0 .r0 .r1,
  .ldc .r1 .out1Contract,
  .iszero .r1 .r1,
  .mul .r0 .r0 .r1,
  .assert .r0
]

/-- `crates/cmyk-vm/programs/partial_offer.asm` (32 instructions, R1-hardened). -/
def partialOfferProg : List Instr := [
  .ldc .r0 .out0Owner,
  .ldc .r1 .out0Asset,
  .ldc .r2 .out0Contract,
  .h3  .r0 .r0 .r1 .r2,
  .ldc .r1 .p0,
  .eq  .r0 .r0 .r1,
  .ldc .r1 .out1Val,
  .ldc .r2 .selfVal,
  .le  .r3 .r1 .r2,
  .mul .r0 .r0 .r3,
  .sub .r2 .r2 .r1,
  .ldc .r3 .p2,
  .mul .r2 .r2 .r3,
  .ldc .r3 .out0Val,
  .ldc .r4 .p3,
  .mul .r3 .r3 .r4,
  .le  .r2 .r2 .r3,
  .mul .r0 .r0 .r2,
  .iszero .r1 .r1,
  .ldc .r2 .out1Contract,
  .ldc .r3 .out1Asset,
  .ldc .r4 .out1Owner,
  .h3  .r2 .r2 .r3 .r4,
  .ldc .r3 .p1,
  .eq  .r2 .r2 .r3,
  .ldc .r3 .out1Params,
  .ldc .r4 .selfParams,
  .eq  .r3 .r3 .r4,
  .mul .r2 .r2 .r3,
  .or  .r2 .r1 .r2,
  .mul .r0 .r0 .r2,
  .assert .r0
]

/-- `crates/cmyk-vm/programs/stream_v2.asm` (29 instructions, R1-hardened). -/
def streamV2Prog : List Instr := [
  .ldc .r0 .selfState,
  .ldc .r1 .epoch,
  .le  .r2 .r0 .r1,
  .sub .r0 .r1 .r0,
  .ldc .r3 .p1,
  .mul .r0 .r0 .r3,
  .ldc .r3 .out0Val,
  .le  .r4 .r3 .r0,
  .mul .r2 .r2 .r4,
  .ldc .r4 .out1Val,
  .add .r4 .r3 .r4,
  .ldc .r5 .selfVal,
  .eq  .r4 .r4 .r5,
  .mul .r2 .r2 .r4,
  .ldc .r4 .out1State,
  .eq  .r4 .r4 .r1,
  .mul .r2 .r2 .r4,
  .ldc .r4 .out1Owner,
  .ldc .r5 .out1Asset,
  .ldc .r6 .out1Contract,
  .h3  .r4 .r4 .r5 .r6,
  .ldc .r5 .p0,
  .eq  .r4 .r4 .r5,
  .mul .r2 .r2 .r4,
  .ldc .r4 .out1Params,
  .ldc .r5 .selfParams,
  .eq  .r4 .r4 .r5,
  .mul .r2 .r2 .r4,
  .assert .r2
]

end Cmyk.Vm
