/-
  Cmyk.EpochPermutation — Theorems 3 & 4 from `plans/02b-cmyk-spec.md §5`.

  Proves:
  1. `sorted_lt252_of_perm` (Finding 3): Nonzero multiset equivalence
     `SameNonzeroMultiset s_tx s_sorted` transfers `< 2^252` bounds from
     folded `low252` keys `s_tx` to `s_sorted` without assuming range bounds
     on `s_sorted`.
  2. `strictly_sorted_with_sentinel` (C3 + Finding 3): Combining derived
     `< 2^252` bounds, `AllNonzero s_sorted`, and `EpochBuildStep`'s consecutive
     modular `assert_lt252` checks yields `StrictlySorted (0 :: s_sorted)`
     (including the IMT zero sentinel).
  3. `imt_absence_implies_not_mem`: In a strictly sorted linked IMT leaf list
     `imtLeaves (0 :: s_sorted)`, any valid absence proof (`k < x` and
     `n = 0 ∨ x < n`) proves `x ∉ 0 :: s_sorted`.
  4. `epoch_perm_no_drop_no_dup_nonzero`: Nonzero multiset equality (matching
     `EpochPermStep`, which skips zero) + `StrictlySorted (0 :: s_sorted)`
     guarantees every nonzero folded key is in the IMT and appears at most once.
  5. `inserted_key_not_provably_absent` (C4 + Finding 3): Any nonzero key
     folded into `s_tx` cannot be proven absent in `imtLeaves (0 :: s_sorted)`,
     even under an alternative `(lo', top')` `low252` witness.
-/

import Cmyk.Field
import Cmyk.Gadgets

namespace Cmyk.EpochPermutation

/-- Strictly ascending list of natural numbers. -/
inductive StrictlySorted : List Nat → Prop where
  | nil : StrictlySorted []
  | single (a : Nat) : StrictlySorted [a]
  | cons {a b : Nat} {xs : List Nat} (hab : a < b) (hrest : StrictlySorted (b :: xs)) :
      StrictlySorted (a :: b :: xs)

/-- Every key in `ks` is strictly below `2^252` (enforced by `low252_gadget` on `s_tx`). -/
def AllLt252 (ks : List Nat) : Prop :=
  ∀ k, k ∈ ks → k < TWO_252

/-- Every key in `ks` is non-zero (enforced by `EpochBuildStep` on active leaves). -/
def AllNonzero (ks : List Nat) : Prop :=
  ∀ k, k ∈ ks → k ≠ 0

/--
  Consecutive modular `assert_lt252` checks enforced by `EpochBuildStep`:
  does NOT assume `< 2^252` on `ks`; those bounds are derived from `s_tx`
  via `SameNonzeroMultiset` (Finding 3).
-/
inductive ConsecutiveLt252Mod : List Nat → Prop where
  | nil : ConsecutiveLt252Mod []
  | single (a : Nat) : ConsecutiveLt252Mod [a]
  | cons {a b : Nat} {xs : List Nat}
      (hlt_mod : (b + PASTA_P - a - 1) % PASTA_P < TWO_252)
      (hrest : ConsecutiveLt252Mod (b :: xs)) :
      ConsecutiveLt252Mod (a :: b :: xs)

/--
  Nonzero multiset equivalence of two key lists (`count x l1 = count x l2` for all `x ≠ 0`),
  matching `EpochPermStep`'s grand-product check which skips zero padding/sentinels.
-/
def SameNonzeroMultiset (l1 l2 : List Nat) : Prop :=
  ∀ x : Nat, x ≠ 0 → l1.count x = l2.count x

/--
  **Theorem 3.0a (Derived `< 2^252` Range Bound via Permutation — Finding 3):**
  If every folded key in `s_tx` is `< 2^252` (from `low252_gadget`), `s_sorted`
  contains only nonzero keys, and `SameNonzeroMultiset s_tx s_sorted` holds,
  then every key in `s_sorted` is `< 2^252`.
-/
theorem sorted_lt252_of_perm
    {s_tx s_sorted : List Nat}
    (htx_lt : AllLt252 s_tx)
    (hperm : SameNonzeroMultiset s_tx s_sorted)
    (hnz : AllNonzero s_sorted) :
    AllLt252 s_sorted := by
  intro k hk
  have hknz : k ≠ 0 := hnz k hk
  have hpos_s : 0 < s_sorted.count k := List.count_pos_iff.mpr hk
  have hpos_tx : 0 < s_tx.count k := by
    rw [hperm k hknz]
    exact hpos_s
  exact htx_lt k (List.count_pos_iff.mp hpos_tx)

/-- Helper: `AllLt252` + `ConsecutiveLt252Mod` implies `StrictlySorted`. -/
theorem strictly_sorted_of_lt252_mod
    {ks : List Nat}
    (hlt : AllLt252 ks)
    (hmod : ConsecutiveLt252Mod ks) :
    StrictlySorted ks := by
  induction hmod with
  | nil => exact StrictlySorted.nil
  | single a => exact StrictlySorted.single a
  | @cons a b xs hlt_mod _ ih =>
    have ha : a < TWO_252 := hlt a (List.mem_cons_self _ _)
    have hb : b < TWO_252 := hlt b (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    have hrest_lt : AllLt252 (b :: xs) := fun k hk => hlt k (List.mem_cons_of_mem _ hk)
    exact StrictlySorted.cons (Cmyk.Gadgets.assert_lt252_sound a b ha hb hlt_mod) (ih hrest_lt)

/--
  **Theorem 3.0b (Sorted IMT with Zero Sentinel — C3 + Finding 3):**
  From `AllLt252 s_tx`, `SameNonzeroMultiset s_tx s_sorted`, `AllNonzero s_sorted`,
  and `ConsecutiveLt252Mod s_sorted`, the full IMT key list `0 :: s_sorted`
  (starting at the sentinel `0`) is `StrictlySorted`.
-/
theorem strictly_sorted_with_sentinel
    {s_tx s_sorted : List Nat}
    (htx_lt : AllLt252 s_tx)
    (hperm : SameNonzeroMultiset s_tx s_sorted)
    (hnz : AllNonzero s_sorted)
    (hmod : ConsecutiveLt252Mod s_sorted) :
    StrictlySorted (0 :: s_sorted) := by
  have hs_lt : AllLt252 s_sorted := sorted_lt252_of_perm htx_lt hperm hnz
  have hs_sorted : StrictlySorted s_sorted := strictly_sorted_of_lt252_mod hs_lt hmod
  cases s_sorted with
  | nil => exact StrictlySorted.single 0
  | cons a rest =>
    have ha_nz : a ≠ 0 := hnz a (List.mem_cons_self _ _)
    have h0a : 0 < a := by omega
    exact StrictlySorted.cons h0a hs_sorted

/-- Every element in the tail of a strictly sorted list is strictly greater than the head. -/
theorem strictly_sorted_head_lt_tail {a : Nat} {xs : List Nat}
    (hs : StrictlySorted (a :: xs)) : ∀ y ∈ xs, a < y := by
  induction xs generalizing a with
  | nil =>
    intro y hy
    cases hy
  | cons b ys ih =>
    cases hs with
    | cons hab hrest =>
      intro y hy
      cases hy with
      | head => exact hab
      | tail _ hmem =>
        have hby : b < y := ih hrest y hmem
        exact Nat.lt_trans hab hby

/--
  **Theorem 3a (No Duplicate Keys in Sorted Epoch IMT):**
  Any strictly sorted list has pairwise distinct elements (`Nodup`).
-/
theorem strictly_sorted_nodup {ks : List Nat} (hs : StrictlySorted ks) : ks.Nodup := by
  induction ks with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    have hnotmem : a ∉ xs := by
      intro hmem
      have hlt : a < a := strictly_sorted_head_lt_tail hs a hmem
      exact Nat.lt_irrefl a hlt
    have htail : StrictlySorted xs := by
      cases hs with
      | single _ => exact StrictlySorted.nil
      | cons _ hrest => exact hrest
    exact List.nodup_cons.mpr ⟨hnotmem, ih htail⟩

/-- Builds the linked IMT leaf list `(k_i, n_i)` from a key list, with `n_last = 0`. -/
def imtLeaves : List Nat → List (Nat × Nat)
  | [] => []
  | [k] => [(k, 0)]
  | k :: k' :: rest => (k, k') :: imtLeaves (k' :: rest)

/-- Every leaf's key `k` in `imtLeaves ks` is a member of `ks`. -/
theorem imtLeaves_fst_mem {ks : List Nat} {k n : Nat} (h : (k, n) ∈ imtLeaves ks) : k ∈ ks := by
  induction ks with
  | nil => simp [imtLeaves] at h
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [imtLeaves, List.mem_singleton, Prod.mk.injEq] at h
      have ⟨hka, _⟩ := h
      subst hka
      exact List.mem_cons_self _ _
    | cons b ys =>
      simp only [imtLeaves, List.mem_cons, Prod.mk.injEq] at h
      cases h with
      | inl hhead =>
        have ⟨hka, _⟩ := hhead
        subst hka
        exact List.mem_cons_self _ _
      | inr htail =>
        exact List.mem_cons_of_mem _ (ih htail)

/--
  **Theorem 3b (Sorted IMT Absence Soundness):**
  If `ks` is strictly sorted (in particular `0 :: s_sorted`) and
  `(k, n) ∈ imtLeaves ks` satisfies `k < x` and `(n = 0 ∨ x < n)`, then `x ∉ ks`.
-/
theorem imt_absence_implies_not_mem
    {ks : List Nat} (hs : StrictlySorted ks)
    {k n x : Nat}
    (hleaf : (k, n) ∈ imtLeaves ks)
    (hlo : k < x) (hhi : n = 0 ∨ x < n) :
    x ∉ ks := by
  induction ks with
  | nil =>
    simp [imtLeaves] at hleaf
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [imtLeaves, List.mem_singleton, Prod.mk.injEq] at hleaf
      have ⟨hka, _⟩ := hleaf
      subst hka
      intro hx
      simp only [List.mem_singleton] at hx
      omega
    | cons b ys =>
      cases hs with
      | cons hab hrest =>
        simp only [imtLeaves, List.mem_cons, Prod.mk.injEq] at hleaf
        cases hleaf with
        | inl hhead =>
          have ⟨hka, hnb⟩ := hhead
          rw [hka] at hlo
          rw [hnb] at hhi
          have hxb : x < b := by
            cases hhi with
            | inl hzero => omega
            | inr hlt => exact hlt
          intro hx
          cases hx with
          | head => omega
          | tail _ hmem =>
            cases hmem with
            | head => omega
            | tail _ hmem_ys =>
              have hby : b < x := strictly_sorted_head_lt_tail hrest x hmem_ys
              omega
        | inr htail_leaf =>
          have hnot_tail : x ∉ b :: ys := ih hrest htail_leaf
          intro hx
          cases hx with
          | head =>
            have hk_mem : k ∈ b :: ys := imtLeaves_fst_mem htail_leaf
            have hxk : x < k := strictly_sorted_head_lt_tail (StrictlySorted.cons hab hrest) k hk_mem
            omega
          | tail _ hmem => exact hnot_tail hmem

/-- Any key appears at most once in a strictly sorted list. -/
theorem strictly_sorted_count_le_one {ks : List Nat} (hs : StrictlySorted ks) (x : Nat) :
    ks.count x ≤ 1 := by
  induction ks with
  | nil => simp
  | cons a xs ih =>
    have hnotmem : a ∉ xs := by
      intro hmem
      exact Nat.lt_irrefl a (strictly_sorted_head_lt_tail hs a hmem)
    have htail : StrictlySorted xs := by
      cases hs with
      | single _ => exact StrictlySorted.nil
      | cons _ hrest => exact hrest
    by_cases hax : a = x
    · subst hax
      have hzero : xs.count a = 0 := List.count_eq_zero.mpr hnotmem
      simp [List.count_cons, hzero]
    · have hbeq : (a == x) = false := beq_false_of_ne hax
      simp [List.count_cons, hbeq, ih htail]

/--
  **Theorem 4 (Batched Epoch Permutation Soundness — Nonzero Multiset):**
  Given `SameNonzeroMultiset s_tx s_sorted` (skipping zero padding/sentinels)
  and `StrictlySorted s_sorted`:
  1. Every nonzero key in `s_tx` appears in `s_sorted` and vice versa.
  2. Every nonzero key appears at most once in `s_tx`.
-/
theorem epoch_perm_no_drop_no_dup_nonzero
    {s_tx s_sorted : List Nat}
    (hperm : SameNonzeroMultiset s_tx s_sorted)
    (hsorted : StrictlySorted s_sorted) :
    (∀ x, x ≠ 0 → (x ∈ s_tx ↔ x ∈ s_sorted)) ∧ (∀ x, x ≠ 0 → s_tx.count x ≤ 1) := by
  constructor
  · intro x hnz
    have hc := hperm x hnz
    constructor
    · intro hx
      have hpos : 0 < s_tx.count x := List.count_pos_iff.mpr hx
      rw [hc] at hpos
      exact List.count_pos_iff.mp hpos
    · intro hx
      have hpos : 0 < s_sorted.count x := List.count_pos_iff.mpr hx
      rw [← hc] at hpos
      exact List.count_pos_iff.mp hpos
  · intro x hnz
    rw [hperm x hnz]
    exact strictly_sorted_count_le_one hsorted x

/--
  **Theorem 3c (Inserted Key Is Not Provably Absent — C4 + Finding 3):**
  Suppose every folded key in `s_tx` is `< 2^252` (`low252_gadget`), `s_sorted`
  consists of nonzero keys passing `ConsecutiveLt252Mod`, and
  `SameNonzeroMultiset s_tx s_sorted` holds. Then for any nonzero `lo ∈ s_tx`
  reconstructing to `nf`, no valid IMT absence proof in `imtLeaves (0 :: s_sorted)`
  (including the zero sentinel leaf) can prove `lo'` absent for any `(lo', top')`
  reconstructing to the same `nf`.
-/
theorem inserted_key_not_provably_absent
    {s_tx s_sorted : List Nat}
    (htx_lt : AllLt252 s_tx)
    (hperm : SameNonzeroMultiset s_tx s_sorted)
    (hnz : AllNonzero s_sorted)
    (hmod : ConsecutiveLt252Mod s_sorted)
    {nf lo top k n : Nat}
    (hlo_nz : lo ≠ 0)
    (hlo : lo < TWO_252) (htop : top < 4)
    (h_in_tx : lo ∈ s_tx)
    (h_recon_eq : (lo + TWO_252 * top) % PASTA_P = nf)
    -- Attacker tries to prove absence of some `lo'` reconstructing to the same `nf`:
    {lo' top' : Nat}
    (hlo' : lo' < TWO_252) (htop' : top' < 4)
    (h_recon_eq' : (lo' + TWO_252 * top') % PASTA_P = nf)
    (hleaf : (k, n) ∈ imtLeaves (0 :: s_sorted))
    (h_abs_lo : k < lo') (h_abs_hi : n = 0 ∨ lo' < n) :
    False := by
  have hsorted_full : StrictlySorted (0 :: s_sorted) :=
    strictly_sorted_with_sentinel htx_lt hperm hnz hmod
  have hsorted : StrictlySorted s_sorted := by
    cases hsorted_full with
    | single _ => exact StrictlySorted.nil
    | cons _ hrest => exact hrest
  have heq_mod : (lo + TWO_252 * top) % PASTA_P = (lo' + TWO_252 * top') % PASTA_P := by
    rw [h_recon_eq, h_recon_eq']
  have ⟨hlo_eq, _⟩ := Cmyk.Gadgets.low252_split_unique lo top lo' top' hlo htop hlo' htop' heq_mod
  subst hlo_eq
  have hmem_sorted : lo ∈ s_sorted :=
    (epoch_perm_no_drop_no_dup_nonzero hperm hsorted).1 lo hlo_nz |>.mp h_in_tx
  have hmem_full : lo ∈ 0 :: s_sorted := List.mem_cons_of_mem 0 hmem_sorted
  have hnot_mem : lo ∉ 0 :: s_sorted :=
    imt_absence_implies_not_mem hsorted_full hleaf h_abs_lo h_abs_hi
  exact hnot_mem hmem_full

end Cmyk.EpochPermutation
