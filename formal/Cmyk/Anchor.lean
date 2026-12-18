/-
  Cmyk.Anchor — Formal Verification of `cmyk-epoch::anchor` Fork-Choice & L1 Finality.
  Mirrors `crates/cmyk-epoch/src/anchor.rs` (`EpochAnchorCandidate`, `select_canonical_epoch`).

  Proves:
  1. Soundness (`select_canonical_sound`): any selected anchor is valid, meets
     `min_confirmations`, and minimizes `(block_height, tx_index)` over all valid candidates.
  2. Completeness (`select_canonical_complete`): if any valid confirmed candidate exists,
     fork-choice returns `some w` (liveness).
  3. Order-independence / Agreement (`select_canonical_agreement`): two honest nodes
     observing the same set of valid anchors in any order agree on the exact same
     canonical anchor (assuming distinct L1 positions `(block_height, tx_index)`).
  4. Finality / Reorg Safety (`finalized_anchor_irreversible`): once an anchor `w` is
     selected, appending any set of later-block competing anchors (`block_height > w.block_height`)
     never displaces `w`.
-/

namespace Cmyk.Anchor

/-- L1-anchored epoch candidate mirroring `cmyk_epoch::anchor::EpochAnchorCandidate`. -/
structure Candidate where
  epoch           : Nat
  prev_chain_head : Nat
  chain_end       : Nat
  imt_root        : Nat
  block_height    : Nat
  tx_index        : Nat
  confirmations   : Nat
  proof_valid     : Bool
  deriving DecidableEq

/-- Lexicographic L1 position order `(block_height, tx_index)`. -/
def posLe (a b : Candidate) : Prop :=
  a.block_height < b.block_height ∨
  (a.block_height = b.block_height ∧ a.tx_index ≤ b.tx_index)

def posLtBool (a b : Candidate) : Bool :=
  (a.block_height < b.block_height) ||
  (a.block_height == b.block_height && a.tx_index < b.tx_index)

/-- Validity predicate mirroring `select_canonical_epoch`'s filter. -/
def isEligible (exp_epoch exp_prev min_conf : Nat) (c : Candidate) : Bool :=
  c.proof_valid &&
  (c.epoch == exp_epoch) &&
  (c.prev_chain_head == exp_prev) &&
  (min_conf ≤ c.confirmations)

/-- Exact model of `select_canonical_epoch`: picks the first eligible candidate
    minimizing `(block_height, tx_index)`. -/
def selectAux (exp_epoch exp_prev min_conf : Nat) :
    List Candidate → Option Candidate → Option Candidate
  | [], best => best
  | c :: rest, best =>
    if isEligible exp_epoch exp_prev min_conf c then
      match best with
      | none => selectAux exp_epoch exp_prev min_conf rest (some c)
      | some b =>
        if posLtBool c b then
          selectAux exp_epoch exp_prev min_conf rest (some c)
        else
          selectAux exp_epoch exp_prev min_conf rest (some b)
    else
      selectAux exp_epoch exp_prev min_conf rest best

def selectCanonical (exp_epoch exp_prev min_conf : Nat) (cs : List Candidate) :
    Option Candidate :=
  selectAux exp_epoch exp_prev min_conf cs none

-- ============================================================================
-- Helper Order Lemmas
-- ============================================================================

theorem posLe_refl (a : Candidate) : posLe a a :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

theorem posLe_trans {a b c : Candidate} (hab : posLe a b) (hbc : posLe b c) : posLe a c := by
  cases hab with
  | inl h1 =>
    cases hbc with
    | inl h2 => exact Or.inl (Nat.lt_trans h1 h2)
    | inr h2 => exact Or.inl (h2.1 ▸ h1)
  | inr h1 =>
    cases hbc with
    | inl h2 => exact Or.inl (h1.1.symm ▸ h2)
    | inr h2 => exact Or.inr ⟨h1.1.trans h2.1, Nat.le_trans h1.2 h2.2⟩

theorem posLe_antisymm_pos {a b : Candidate} (hab : posLe a b) (hba : posLe b a) :
    a.block_height = b.block_height ∧ a.tx_index = b.tx_index := by
  cases hab with
  | inl h1 =>
    cases hba with
    | inl h2 => omega
    | inr h2 => omega
  | inr h1 =>
    cases hba with
    | inl h2 => omega
    | inr h2 => exact ⟨h1.1, Nat.le_antisymm h1.2 h2.2⟩

theorem posLtBool_true_imp {a b : Candidate} (h : posLtBool a b = true) : posLe a b := by
  unfold posLtBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  cases h with
  | inl hlt => exact Or.inl hlt
  | inr heq => exact Or.inr ⟨heq.1, Nat.le_of_lt heq.2⟩

theorem posLtBool_false_imp {a b : Candidate} (h : posLtBool a b = false) : posLe b a := by
  unfold posLtBool at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
  have ⟨h1, h2⟩ := h
  by_cases heq : a.block_height = b.block_height
  · cases h2 with
    | inl hne => exact absurd heq hne
    | inr hnlt => exact Or.inr ⟨heq.symm, by omega⟩
  · exact Or.inl (by omega)

-- ============================================================================
-- Core Fork-Choice & Finality Theorems
-- ============================================================================

private theorem selectAux_sound {e p m : Nat} :
    ∀ (cs : List Candidate) (best : Option Candidate) (w : Candidate),
      (∀ b, best = some b → isEligible e p m b = true) →
      selectAux e p m cs best = some w →
      isEligible e p m w = true ∧
      (w ∈ cs ∨ best = some w) ∧
      (∀ b, best = some b → posLe w b) ∧
      (∀ c, c ∈ cs → isEligible e p m c = true → posLe w c)
  | [], best, w, hbest, hsel => by
    simp only [selectAux] at hsel
    have hw_eq : best = some w := hsel
    refine ⟨hbest w hw_eq, Or.inr hw_eq, ?_, ?_⟩
    · intro b hb; rw [hw_eq] at hb; cases hb; exact posLe_refl w
    · intro c hc; cases hc
  | c :: rest, best, w, hbest, hsel => by
    simp only [selectAux] at hsel
    by_cases helig : isEligible e p m c = true
    · simp only [helig, ite_true] at hsel
      cases best with
      | none =>
        have hbest' : ∀ b, some c = some b → isEligible e p m b = true := by
          intro b hb; cases hb; exact helig
        have ⟨hw_e, hw_m, hw_b, hw_r⟩ := selectAux_sound rest (some c) w hbest' hsel
        refine ⟨hw_e, ?_, ?_, ?_⟩
        · cases hw_m with
          | inl hm => exact Or.inl (List.mem_cons_of_mem c hm)
          | inr hm => cases hm; exact Or.inl (List.mem_cons_self c rest)
        · intro b hb; cases hb
        · intro x hx hxe
          cases hx with
          | head => exact hw_b c rfl
          | tail _ hxr => exact hw_r x hxr hxe
      | some b =>
        by_cases hlt : posLtBool c b = true
        · simp only [hlt, ite_true] at hsel
          have hbest' : ∀ x, some c = some x → isEligible e p m x = true := by
            intro x hx; cases hx; exact helig
          have ⟨hw_e, hw_m, hw_b, hw_r⟩ := selectAux_sound rest (some c) w hbest' hsel
          refine ⟨hw_e, ?_, ?_, ?_⟩
          · cases hw_m with
            | inl hm => exact Or.inl (List.mem_cons_of_mem c hm)
            | inr hm => cases hm; exact Or.inl (List.mem_cons_self c rest)
          · intro b' hb'; cases hb'
            exact posLe_trans (hw_b c rfl) (posLtBool_true_imp hlt)
          · intro x hx hxe
            cases hx with
            | head => exact hw_b c rfl
            | tail _ hxr => exact hw_r x hxr hxe
        · have hltf : posLtBool c b = false := by cases h : posLtBool c b <;> simp_all
          simp only [hltf, Bool.false_eq_true, ite_false] at hsel
          have ⟨hw_e, hw_m, hw_b, hw_r⟩ := selectAux_sound rest (some b) w hbest hsel
          refine ⟨hw_e, ?_, hw_b, ?_⟩
          · cases hw_m with
            | inl hm => exact Or.inl (List.mem_cons_of_mem c hm)
            | inr hm => exact Or.inr hm
          · intro x hx hxe
            cases hx with
            | head => exact posLe_trans (hw_b b rfl) (posLtBool_false_imp hltf)
            | tail _ hxr => exact hw_r x hxr hxe
    · have heligf : isEligible e p m c = false := by cases h : isEligible e p m c <;> simp_all
      simp only [heligf, Bool.false_eq_true, ite_false] at hsel
      have ⟨hw_e, hw_m, hw_b, hw_r⟩ := selectAux_sound rest best w hbest hsel
      refine ⟨hw_e, ?_, hw_b, ?_⟩
      · cases hw_m with
        | inl hm => exact Or.inl (List.mem_cons_of_mem c hm)
        | inr hm => exact Or.inr hm
      · intro x hx hxe
        cases hx with
        | head => simp [heligf] at hxe
        | tail _ hxr => exact hw_r x hxr hxe

/--
  **Theorem 7.1 (`select_canonical_epoch` Soundness & Minimality):**
  Any anchor `w` chosen by `selectCanonical` is a member of `cs`, passes all
  validity/confirmation checks, and minimizes `(block_height, tx_index)` over
  every eligible candidate in `cs`.
-/
theorem select_canonical_sound
    {e p m : Nat} {cs : List Candidate} {w : Candidate}
    (hsel : selectCanonical e p m cs = some w) :
    w ∈ cs ∧
    isEligible e p m w = true ∧
    (∀ c, c ∈ cs → isEligible e p m c = true → posLe w c) := by
  have hnone : ∀ b, (none : Option Candidate) = some b → isEligible e p m b = true := by
    intro b hb; cases hb
  have ⟨hw_e, hw_m, _, hw_all⟩ := selectAux_sound cs none w hnone hsel
  cases hw_m with
  | inl hm => exact ⟨hm, hw_e, hw_all⟩
  | inr hm => cases hm

private theorem selectAux_some_nonnone {e p m : Nat} :
    ∀ (cs : List Candidate) (b : Candidate),
      ∃ w, selectAux e p m cs (some b) = some w
  | [], b => ⟨b, rfl⟩
  | c :: rest, b => by
    simp only [selectAux]
    by_cases h1 : isEligible e p m c = true
    · simp only [h1, ite_true]
      by_cases h2 : posLtBool c b = true
      · simp only [h2, ite_true]; exact selectAux_some_nonnone rest c
      · have h2f : posLtBool c b = false := by cases h : posLtBool c b <;> simp_all
        simp only [h2f, Bool.false_eq_true, ite_false]; exact selectAux_some_nonnone rest b
    · have h1f : isEligible e p m c = false := by cases h : isEligible e p m c <;> simp_all
      simp only [h1f, Bool.false_eq_true, ite_false]; exact selectAux_some_nonnone rest b

private theorem selectAux_complete {e p m : Nat} :
    ∀ (cs : List Candidate) (best : Option Candidate),
      (∃ c, c ∈ cs ∧ isEligible e p m c = true) →
      ∃ w, selectAux e p m cs best = some w
  | [], _, ⟨c, hc, _⟩ => by cases hc
  | c :: rest, best, ⟨x, hx, hxe⟩ => by
    simp only [selectAux]
    by_cases hc : isEligible e p m c = true
    · simp only [hc, ite_true]
      cases best with
      | none => exact selectAux_some_nonnone rest c
      | some b =>
        by_cases hlt : posLtBool c b = true
        · simp only [hlt, ite_true]; exact selectAux_some_nonnone rest c
        · have hltf : posLtBool c b = false := by cases h : posLtBool c b <;> simp_all
          simp only [hltf, Bool.false_eq_true, ite_false]; exact selectAux_some_nonnone rest b
    · have hcf : isEligible e p m c = false := by cases h : isEligible e p m c <;> simp_all
      simp only [hcf, Bool.false_eq_true, ite_false]
      cases hx with
      | head => simp [hcf] at hxe
      | tail _ hxr => exact selectAux_complete rest best ⟨x, hxr, hxe⟩

/--
  **Theorem 7.2 (Liveness / Completeness):**
  If at least one valid, confirmed anchor exists in `cs`, `selectCanonical`
  always returns `some w`.
-/
theorem select_canonical_complete
    {e p m : Nat} {cs : List Candidate}
    (hex : ∃ c, c ∈ cs ∧ isEligible e p m c = true) :
    ∃ w, selectCanonical e p m cs = some w :=
  selectAux_complete cs none hex

/--
  **Theorem 7.3 (Order-Independence / Cross-Node Consensus Safety):**
  If two honest nodes observe the same set of candidates in arbitrary orders
  (`∀ c, c ∈ cs1 ↔ c ∈ cs2`), and L1 block positions uniquely identify anchors
  (`∀ a b, a ∈ cs1 → b ∈ cs1 → a.block_height = b.block_height → a.tx_index = b.tx_index → a = b`),
  then both nodes select the **exact same canonical epoch anchor** (`w1 = w2`).
-/
theorem select_canonical_agreement
    {e p m : Nat} {cs1 cs2 : List Candidate} {w1 w2 : Candidate}
    (hsame : ∀ c, c ∈ cs1 ↔ c ∈ cs2)
    (huniq : ∀ a b, a ∈ cs1 → b ∈ cs1 →
      a.block_height = b.block_height → a.tx_index = b.tx_index → a = b)
    (h1 : selectCanonical e p m cs1 = some w1)
    (h2 : selectCanonical e p m cs2 = some w2) :
    w1 = w2 := by
  have ⟨hw1_in1, hw1_e, hw1_min⟩ := select_canonical_sound h1
  have ⟨hw2_in2, hw2_e, hw2_min⟩ := select_canonical_sound h2
  have hw2_in1 : w2 ∈ cs1 := (hsame w2).mpr hw2_in2
  have hw1_in2 : w1 ∈ cs2 := (hsame w1).mp hw1_in1
  have hle12 : posLe w1 w2 := hw1_min w2 hw2_in1 hw2_e
  have hle21 : posLe w2 w1 := hw2_min w1 hw1_in2 hw1_e
  have ⟨hh, ht⟩ := posLe_antisymm_pos hle12 hle21
  exact huniq w1 w2 hw1_in1 hw2_in1 hh ht

/--
  **Theorem 7.4 (Finality / Irreversibility against Later Competing Provers):**
  Once an anchor `w` is selected from `cs`, appending any list `later` of
  competing anchors whose L1 block height is strictly greater than `w.block_height`
  (i.e. confirmed after `w` under Bitcoin common-prefix finality) can **never**
  displace `w` (assuming unique L1 positions in `cs`).
-/
theorem finalized_anchor_irreversible
    {e p m : Nat} {cs later : List Candidate} {w w' : Candidate}
    (huniq : ∀ a b, a ∈ cs → b ∈ cs →
      a.block_height = b.block_height → a.tx_index = b.tx_index → a = b)
    (hlater : ∀ c, c ∈ later → w.block_height < c.block_height)
    (h1 : selectCanonical e p m cs = some w)
    (h2 : selectCanonical e p m (cs ++ later) = some w') :
    w' = w := by
  have ⟨hw_in, hw_e, hw_min⟩ := select_canonical_sound h1
  have ⟨hw'_in, hw'_e, hw'_min⟩ := select_canonical_sound h2
  have hle_w'_w : posLe w' w := hw'_min w (List.mem_append_left later hw_in) hw_e
  cases List.mem_append.mp hw'_in with
  | inr h_in_later =>
    have hgt : w.block_height < w'.block_height := hlater w' h_in_later
    cases hle_w'_w with
    | inl hlt => omega
    | inr heq => omega
  | inl h_in_cs =>
    have hle_w_w' : posLe w w' := hw_min w' h_in_cs hw'_e
    have ⟨hh, ht⟩ := posLe_antisymm_pos hle_w'_w hle_w_w'
    exact huniq w' w h_in_cs hw_in hh ht

end Cmyk.Anchor
