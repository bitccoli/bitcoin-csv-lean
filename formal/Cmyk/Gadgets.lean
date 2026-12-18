/-
  Cmyk.Gadgets — Formal soundness proofs for `crates/cmyk-gadgets/src/lib.rs`.

  Proves:
  1. `low252_split_unique`: uniqueness of the 252-bit + 2-bit decomposition in `F_p`
     (rules out the 02cf9c7 alternative-split double-spend class).
  2. `low252_matches_native`: in-circuit `(lo, top)` matches native `(x % 2^252, x / 2^252)`.
  3. `assert_lt252_sound`: 252-bit strict ordering has no modular wrap-around when `a, b < 2^252`.
  4. `assert_lt252_cond_spec`: unified conditional ordering spec for boolean `c ∈ {0, 1}`
     (`(c * ((b - a - 1) mod p)) mod p < 2^252 ↔ (c = 1 → a < b)`).
  5. `assert_range64_sum4_lt_p`: 64-bit range check prevents wrap-around in small sums.
-/

import Cmyk.Field

namespace Cmyk.Gadgets

/-- Any 252-bit `lo` plus 2-bit `top` scaled by `2^252` is strictly below `PASTA_P`. -/
theorem low252_recon_lt_p (lo top : Nat) (hlo : lo < TWO_252) (htop : top < 4) :
    lo + TWO_252 * top < PASTA_P := by
  have h1 : 4 * TWO_252 = TWO_254 := two252_mul_four
  have h2 : TWO_254 < PASTA_P := two254_lt_pasta_p
  have h3 : TWO_252 * top ≤ 3 * TWO_252 := by
    have : top ≤ 3 := by omega
    calc TWO_252 * top ≤ TWO_252 * 3 := Nat.mul_le_mul_left TWO_252 this
      _ = 3 * TWO_252 := Nat.mul_comm TWO_252 3
  omega

/--
  **Theorem (`cmyk_gadgets::low252` uniqueness):**
  If two valid prover witnesses `(lo1, top1)` and `(lo2, top2)` with `lo_i < 2^252`
  and 2-bit `top_i < 4` reconstruct to the same element in `F_p`, then they are
  identical (`lo1 = lo2` and `top1 = top2`).
-/
theorem low252_split_unique
    (lo1 top1 lo2 top2 : Nat)
    (hlo1 : lo1 < TWO_252) (htop1 : top1 < 4)
    (hlo2 : lo2 < TWO_252) (htop2 : top2 < 4)
    (heq : (lo1 + TWO_252 * top1) % PASTA_P = (lo2 + TWO_252 * top2) % PASTA_P) :
    lo1 = lo2 ∧ top1 = top2 := by
  have hlt1 : lo1 + TWO_252 * top1 < PASTA_P := low252_recon_lt_p lo1 top1 hlo1 htop1
  have hlt2 : lo2 + TWO_252 * top2 < PASTA_P := low252_recon_lt_p lo2 top2 hlo2 htop2
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq
  have htop_eq : top1 = top2 := by
    apply Classical.byContradiction
    intro hne
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt =>
      have : top1 + 1 ≤ top2 := hlt
      have hmul : TWO_252 * (top1 + 1) ≤ TWO_252 * top2 := Nat.mul_le_mul_left TWO_252 this
      rw [Nat.mul_succ] at hmul
      omega
    | inr hgt =>
      have : top2 + 1 ≤ top1 := hgt
      have hmul : TWO_252 * (top2 + 1) ≤ TWO_252 * top1 := Nat.mul_le_mul_left TWO_252 this
      rw [Nat.mul_succ] at hmul
      omega
  subst htop_eq
  exact ⟨by omega, rfl⟩

/--
  **Theorem (`cmyk_gadgets::low252` native equivalence):**
  Any valid `(lo, top)` witness for `x < PASTA_P` satisfies `lo = x % 2^252`
  and `top = x / 2^252`.
-/
theorem low252_matches_native
    (x lo top : Nat)
    (hlo : lo < TWO_252) (htop : top < 4)
    (heq : (lo + TWO_252 * top) % PASTA_P = x) :
    lo = x % TWO_252 ∧ top = x / TWO_252 := by
  have hlt : lo + TWO_252 * top < PASTA_P := low252_recon_lt_p lo top hlo htop
  rw [Nat.mod_eq_of_lt hlt] at heq
  have hpos : 0 < TWO_252 := two252_pos
  have hmod : x % TWO_252 = lo := by
    rw [← heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have hdiv : x / TWO_252 = top := by
    rw [← heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add]
  exact ⟨hmod.symm, hdiv.symm⟩

/--
  **Theorem (`cmyk_gadgets::assert_lt252` soundness):**
  For `a, b < 2^252`, if `(b - a - 1) mod p < 2^252` (encoded in `Nat` as
  `(b + PASTA_P - a - 1) % PASTA_P < TWO_252`), then `a < b`.
-/
theorem assert_lt252_sound
    (a b : Nat)
    (ha : a < TWO_252) (_hb : b < TWO_252)
    (hdiff : (b + PASTA_P - a - 1) % PASTA_P < TWO_252) :
    a < b := by
  apply Classical.byContradiction
  intro hnot
  have hle : b ≤ a := Nat.le_of_not_lt hnot
  have h2p : 2 * TWO_252 < PASTA_P := two_mul_two252_lt_pasta_p
  have hlt_p : b + PASTA_P - a - 1 < PASTA_P := by omega
  rw [Nat.mod_eq_of_lt hlt_p] at hdiff
  omega

/--
  **Theorem (`cmyk_gadgets::assert_lt252` completeness):**
  For `a < b < 2^252`, `(b + PASTA_P - a - 1) % PASTA_P < 2^252`.
-/
theorem assert_lt252_complete
    (a b : Nat)
    (_ha : a < TWO_252) (hb : b < TWO_252) (hab : a < b) :
    (b + PASTA_P - a - 1) % PASTA_P < TWO_252 := by
  have h2p : 2 * TWO_252 < PASTA_P := two_mul_two252_lt_pasta_p
  have hrew : b + PASTA_P - a - 1 = (b - a - 1) + PASTA_P := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/--
  **Theorem (`cmyk_gadgets::assert_lt252_cond` unified soundness & completeness):**
  For `a, b < 2^252` and boolean `c ∈ {0, 1}`,
  `(c * ((b + PASTA_P - a - 1) % PASTA_P)) % PASTA_P < TWO_252 ↔ (c = 1 → a < b)`.
-/
theorem assert_lt252_cond_spec
    (c a b : Nat)
    (hc : c = 0 ∨ c = 1)
    (ha : a < TWO_252) (hb : b < TWO_252) :
    (c * ((b + PASTA_P - a - 1) % PASTA_P)) % PASTA_P < TWO_252 ↔ (c = 1 → a < b) := by
  cases hc with
  | inl h0 =>
    subst h0
    constructor
    · intro _ h1; omega
    · intro _; simp [two252_pos]
  | inr h1 =>
    subst h1
    rw [Nat.one_mul, Nat.mod_mod]
    constructor
    · intro hcond _
      exact assert_lt252_sound a b ha hb hcond
    · intro hlt
      exact assert_lt252_complete a b ha hb (hlt rfl)

/--
  **Theorem (`cmyk_gadgets::assert_range64` sum bound):**
  Any sum of up to 4 range-checked 64-bit values is strictly below `PASTA_P`.
-/
theorem assert_range64_sum4_lt_p
    (v0 v1 v2 v3 : Nat)
    (h0 : v0 < TWO_64) (h1 : v1 < TWO_64) (h2 : v2 < TWO_64) (h3 : v3 < TWO_64) :
    v0 + v1 + v2 + v3 < PASTA_P := by
  have h4 := four_u64_lt_pasta_p
  omega

end Cmyk.Gadgets
