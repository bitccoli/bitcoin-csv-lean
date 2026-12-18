/-
  Cmyk.Conservation — Theorems 1 & 2 from `plans/02b-cmyk-spec.md §5`.

  Proves:
  1. `conservation_no_overflow`: single-asset 2-in / 3-out + fee modular balance
     implies exact `Nat` value conservation.
  2. `two_asset_conservation_sound` (C1): full two-asset conservation over the
     actual indicator equations (`same_asset`, `m0`, `m1`, unmatched outputs = 0,
     fee charged to `in0.asset`) from `enforce_conservation` in `cmyk-tx`.
  3. `merge_conservation_no_overflow`: exact `Nat` conservation for 2..=4 plain merges.
  4. `mint_turnstile_cap_invariant`: inductive proof that cumulative minted supply
     along any linked `TxMint` chain starting at `state = 0` never exceeds `cap`.
-/

import Cmyk.Field

namespace Cmyk.Conservation

/--
  **Theorem 1a (Single-Asset Modular-to-Exact Conservation):**
  Given 64-bit range-checked values `in0, in1, out0, out1, out2, fee`,
  modular equality in `F_p` implies exact `Nat` equality.
-/
theorem conservation_no_overflow
    (in0 in1 out0 out1 out2 fee : Nat)
    (hin0 : in0 < TWO_64) (hin1 : in1 < TWO_64)
    (ho0 : out0 < TWO_64) (ho1 : out1 < TWO_64) (ho2 : out2 < TWO_64)
    (hfee : fee < TWO_64)
    (hmod : (out0 + out1 + out2 + fee) % PASTA_P = (in0 + in1) % PASTA_P) :
    out0 + out1 + out2 + fee = in0 + in1 := by
  have h4 := four_u64_lt_pasta_p
  have h_lhs : out0 + out1 + out2 + fee < PASTA_P := by omega
  have h_rhs : in0 + in1 < PASTA_P := by omega
  rw [Nat.mod_eq_of_lt h_lhs, Nat.mod_eq_of_lt h_rhs] at hmod
  exact hmod

/-- Conditional value contribution: `v` if `cond` holds, else `0`. -/
def valIf (cond : Bool) (v : Nat) : Nat :=
  if cond then v else 0

/--
  Circuit constraints of `enforce_conservation` (`crates/cmyk-tx/src/lib.rs`):
  two inputs `(in0_v, in0_a)`, `(in1_v, in1_a)`, three outputs `(o0_v, o0_a)`,
  `(o1_v, o1_a)`, `(o2_v, o2_a)`, and `fee` (always charged in `in0_a`).
-/
structure TwoAssetBalance where
  in0_v : Nat
  in0_a : Nat
  in1_v : Nat
  in1_a : Nat
  o0_v : Nat
  o0_a : Nat
  o1_v : Nat
  o1_a : Nat
  o2_v : Nat
  o2_a : Nat
  fee : Nat
  -- 64-bit range checks on all values and fee
  h_in0 : in0_v < TWO_64
  h_in1 : in1_v < TWO_64
  h_o0  : o0_v < TWO_64
  h_o1  : o1_v < TWO_64
  h_o2  : o2_v < TWO_64
  h_fee : fee < TWO_64
  -- Unmatched outputs (whose asset matches neither in0_a nor in1_a) must have value 0
  h_u0  : o0_a ≠ in0_a → o0_a ≠ in1_a → o0_v = 0
  h_u1  : o1_a ≠ in0_a → o1_a ≠ in1_a → o1_v = 0
  h_u2  : o2_a ≠ in0_a → o2_a ≠ in1_a → o2_v = 0
  -- Asset-0 balance equation (when in0_a == in1_a, in1_v joins the asset-0 bucket)
  h_eq0 :
    (valIf (o0_a == in0_a) o0_v + valIf (o1_a == in0_a) o1_v + valIf (o2_a == in0_a) o2_v + fee) % PASTA_P =
    (in0_v + valIf (in0_a == in1_a) in1_v) % PASTA_P
  -- Asset-1 balance equation (active when in0_a != in1_a)
  h_eq1 :
    in0_a ≠ in1_a →
    (valIf (o0_a == in1_a) o0_v + valIf (o1_a == in1_a) o1_v + valIf (o2_a == in1_a) o2_v) % PASTA_P =
    in1_v % PASTA_P

private theorem valIf_le (b : Bool) (v : Nat) : valIf b v ≤ v := by
  cases b <;> simp [valIf]

/--
  **Theorem 1b (Full Two-Asset Per-Asset Conservation — C1):**
  For any transaction satisfying `TwoAssetBalance` and ANY asset `a : Nat`,
  the exact natural-number sum of output values in asset `a` plus the fee
  (if `a = in0_a`) equals the exact natural-number sum of input values in asset `a`.
-/
theorem two_asset_conservation_sound (tx : TwoAssetBalance) (a : Nat) :
    valIf (tx.o0_a == a) tx.o0_v +
    valIf (tx.o1_a == a) tx.o1_v +
    valIf (tx.o2_a == a) tx.o2_v +
    valIf (tx.in0_a == a) tx.fee =
    valIf (tx.in0_a == a) tx.in0_v +
    valIf (tx.in1_a == a) tx.in1_v := by
  have h4 := four_u64_lt_pasta_p
  have h0_le := valIf_le (tx.o0_a == tx.in0_a) tx.o0_v
  have h1_le := valIf_le (tx.o1_a == tx.in0_a) tx.o1_v
  have h2_le := valIf_le (tx.o2_a == tx.in0_a) tx.o2_v
  have hin1_le := valIf_le (tx.in0_a == tx.in1_a) tx.in1_v
  have h0_v := tx.h_o0; have h1_v := tx.h_o1; have h2_v := tx.h_o2
  have hin0_v := tx.h_in0; have hin1_v := tx.h_in1; have hfee_v := tx.h_fee
  -- Lift h_eq0 from mod PASTA_P to exact Nat equality.
  have h_exact0 :
      valIf (tx.o0_a == tx.in0_a) tx.o0_v + valIf (tx.o1_a == tx.in0_a) tx.o1_v +
      valIf (tx.o2_a == tx.in0_a) tx.o2_v + tx.fee =
      tx.in0_v + valIf (tx.in0_a == tx.in1_a) tx.in1_v := by
    have h_lhs : valIf (tx.o0_a == tx.in0_a) tx.o0_v + valIf (tx.o1_a == tx.in0_a) tx.o1_v +
        valIf (tx.o2_a == tx.in0_a) tx.o2_v + tx.fee < PASTA_P := by omega
    have h_rhs : tx.in0_v + valIf (tx.in0_a == tx.in1_a) tx.in1_v < PASTA_P := by omega
    have hmod := tx.h_eq0
    rw [Nat.mod_eq_of_lt h_lhs, Nat.mod_eq_of_lt h_rhs] at hmod
    exact hmod
  by_cases ha0 : a = tx.in0_a
  · -- Case 1: `a = in0_a`
    subst ha0
    have hself : (tx.in0_a == tx.in0_a) = true := beq_self_eq_true tx.in0_a
    by_cases hsame : tx.in0_a = tx.in1_a
    · have h10 : (tx.in1_a == tx.in0_a) = true := by rw [hsame]; exact beq_self_eq_true _
      have h01 : (tx.in0_a == tx.in1_a) = true := by rw [hsame]; exact beq_self_eq_true _
      simp only [hself, h10, h01, valIf, ite_true] at h_exact0 ⊢
      exact h_exact0
    · have h10 : (tx.in1_a == tx.in0_a) = false := beq_false_of_ne (Ne.symm hsame)
      have h01 : (tx.in0_a == tx.in1_a) = false := beq_false_of_ne hsame
      simp only [hself, h10, h01, valIf, ite_true, ite_false] at h_exact0 ⊢
      omega
  · -- Case 2: `a ≠ in0_a`
    have h0a : (tx.in0_a == a) = false := beq_false_of_ne (Ne.symm ha0)
    by_cases ha1 : a = tx.in1_a
    · -- Case 2a: `a = in1_a` (so `in0_a ≠ in1_a`)
      subst ha1
      have hneq : tx.in0_a ≠ tx.in1_a := Ne.symm ha0
      have hmod1 := tx.h_eq1 hneq
      have h0_le1 := valIf_le (tx.o0_a == tx.in1_a) tx.o0_v
      have h1_le1 := valIf_le (tx.o1_a == tx.in1_a) tx.o1_v
      have h2_le1 := valIf_le (tx.o2_a == tx.in1_a) tx.o2_v
      have h_lhs1 : valIf (tx.o0_a == tx.in1_a) tx.o0_v + valIf (tx.o1_a == tx.in1_a) tx.o1_v +
          valIf (tx.o2_a == tx.in1_a) tx.o2_v < PASTA_P := by omega
      have h_rhs1 : tx.in1_v < PASTA_P := by omega
      rw [Nat.mod_eq_of_lt h_lhs1, Nat.mod_eq_of_lt h_rhs1] at hmod1
      have hself1 : (tx.in1_a == tx.in1_a) = true := beq_self_eq_true tx.in1_a
      rw [h0a, hself1]
      simp only [valIf, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero, Nat.zero_add] at hmod1 ⊢
      exact hmod1
    · -- Case 2b: `a ≠ in0_a` and `a ≠ in1_a` -> every output matching `a` has value 0
      have h1a : (tx.in1_a == a) = false := beq_false_of_ne (Ne.symm ha1)
      have ho0z : valIf (tx.o0_a == a) tx.o0_v = 0 := by
        by_cases h : tx.o0_a = a
        · rw [h]; simp only [beq_self_eq_true, valIf, ite_true]
          exact tx.h_u0 (by rw [h]; exact ha0) (by rw [h]; exact ha1)
        · simp [valIf, beq_false_of_ne h]
      have ho1z : valIf (tx.o1_a == a) tx.o1_v = 0 := by
        by_cases h : tx.o1_a = a
        · rw [h]; simp only [beq_self_eq_true, valIf, ite_true]
          exact tx.h_u1 (by rw [h]; exact ha0) (by rw [h]; exact ha1)
        · simp [valIf, beq_false_of_ne h]
      have ho2z : valIf (tx.o2_a == a) tx.o2_v = 0 := by
        by_cases h : tx.o2_a = a
        · rw [h]; simp only [beq_self_eq_true, valIf, ite_true]
          exact tx.h_u2 (by rw [h]; exact ha0) (by rw [h]; exact ha1)
        · simp [valIf, beq_false_of_ne h]
      rw [ho0z, ho1z, ho2z, h0a, h1a]
      rfl

/--
  **Theorem 1c (4-to-1 Merge Value Conservation):**
  Given up to 4 range-checked 64-bit plain inputs `v0..v3`, output `out_val < 2^64`,
  and `fee < 2^64`, modular equality `(out_val + fee) % PASTA_P = (v0 + v1 + v2 + v3) % PASTA_P`
  implies exact `Nat` equality `out_val + fee = v0 + v1 + v2 + v3`.
-/
theorem merge_conservation_no_overflow
    (v0 v1 v2 v3 out_val fee : Nat)
    (h0 : v0 < TWO_64) (h1 : v1 < TWO_64) (h2 : v2 < TWO_64) (h3 : v3 < TWO_64)
    (ho : out_val < TWO_64) (hfee : fee < TWO_64)
    (hmod : (out_val + fee) % PASTA_P = (v0 + v1 + v2 + v3) % PASTA_P) :
    out_val + fee = v0 + v1 + v2 + v3 := by
  have h4 := four_u64_lt_pasta_p
  have h_lhs : out_val + fee < PASTA_P := by omega
  have h_rhs : v0 + v1 + v2 + v3 < PASTA_P := by omega
  rw [Nat.mod_eq_of_lt h_lhs, Nat.mod_eq_of_lt h_rhs] at hmod
  exact hmod

/-- One valid `TxMint` state-coin transition: spends `minted_before`, emits `amount > 0`,
    and creates the next issuer state coin with `minted_after = minted_before + amount ≤ cap`. -/
structure MintStep (cap : Nat) where
  minted_before : Nat
  amount : Nat
  minted_after : Nat
  h_pos : 0 < amount
  h_add : minted_after = minted_before + amount
  h_cap : minted_after ≤ cap

/-- A linked chain of `TxMint` state-coin transitions starting from `start_minted`. -/
inductive MintChain (cap : Nat) : Nat → Nat → List Nat → Prop where
  | nil (s : Nat) (hs : s ≤ cap) : MintChain cap s s []
  | cons {s0 s2 : Nat} {amounts : List Nat} (step : MintStep cap)
      (hlink : step.minted_before = s0)
      (rest : MintChain cap step.minted_after s2 amounts) :
      MintChain cap s0 s2 (step.amount :: amounts)

/-- Sum of a list of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Exact invariant: along any linked `MintChain`, `s0 + sumNat amounts = s_final` and `s_final ≤ cap`. -/
theorem mint_chain_invariant {cap s0 s_final : Nat} {amounts : List Nat}
    (hc : MintChain cap s0 s_final amounts) :
    s0 + sumNat amounts = s_final ∧ s_final ≤ cap := by
  induction hc with
  | nil s hs =>
    exact ⟨by simp [sumNat], hs⟩
  | cons step hlink _ ih =>
    have ⟨hsum, hle⟩ := ih
    have hstep := step.h_add
    constructor
    · simp only [sumNat]
      omega
    · exact hle

/--
  **Theorem 2 (Issuer Supply-Cap Turnstile Soundness):**
  Starting from genesis (`TxRegisterAsset`, `state = 0`), the total minted supply
  across any sequence of linked `TxMint` transitions never exceeds `cap`.
-/
theorem mint_turnstile_cap_invariant {cap s_final : Nat} {amounts : List Nat}
    (hc : MintChain cap 0 s_final amounts) :
    sumNat amounts = s_final ∧ sumNat amounts ≤ cap := by
  have ⟨hsum, hle⟩ := mint_chain_invariant hc
  omega

end Cmyk.Conservation
