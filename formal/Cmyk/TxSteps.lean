/-
  Cmyk.TxSteps — Formal Circuit Models for `TxAuth`, `seal_outputs`, `TxMint`, and `TxMergeSeal`.
  Mirrors `crates/cmyk-tx/src/lib.rs` Steps 8, 11, 12–16, and 25.

  Covers:
  1. `TxAuth` (A1 + R1): unified address binding (`H_addr(pk, nk_commit)`) and mandatory
     `owner_secret` preimage check whenever `pk ≠ 0`.
  2. `seal_outputs` (P1 + Finding 1): issuer-state non-forgeability, plain-output
     canonicalization (`contract = 0 → state = 0 ∧ params_hash = 0`), and pairwise
     distinct derived `rho_k = (H_rho(mk) + k) % p`.
  3. `TxMint`: `F_p`-to-`Nat` turnstile supply-cap soundness (`0 < amount`,
     `minted_before + amount = minted_after ≤ supply_cap`), distinct output `rho`s,
     and inductive multi-mint supply-cap preservation.
  4. `TxMergeSeal`: exact `Nat` merge conservation (`out_val + fee = total_in`),
     `count ≥ 2`, and canonical plain output.
-/

import Cmyk.Field
import Cmyk.Conservation
import Cmyk.Covenants

namespace Cmyk.TxSteps

open Cmyk.Vm
open Cmyk.Covenants

-- ============================================================================
-- 1. `TxAuth` (Step 8) — Unified Address & A1 `owner_secret` Binding
-- ============================================================================

/-- Circuit constraints enforced by `TxAuth` (`crates/cmyk-tx/src/lib.rs`, Step 8). -/
structure TxAuthAccepts
    (H_addr H_pk : Nat → Nat → Nat) (H_mk : Nat → Nat) where
  sp_addr         : Nat
  sp_nk_commit    : Nat
  sp_mk_tag       : Nat
  sp_contract     : Nat
  in0_owner_pk    : Nat
  in0_owner_sec   : Nat
  in0_mk          : Nat
  h_addr_lt       : sp_addr < PASTA_P
  h_pk_lt         : in0_owner_pk < PASTA_P
  h_addr_eq       : H_addr in0_owner_pk sp_nk_commit % PASTA_P = sp_addr
  /-- A1: `(pk ≠ 0) → H_pk(owner_secret, 0) % p = pk`. -/
  h_pk_nonzero_mul :
      ((if in0_owner_pk == 0 then 0 else 1) *
       ((H_pk in0_owner_sec 0 % PASTA_P + PASTA_P - in0_owner_pk) % PASTA_P)) % PASTA_P = 0
  h_mk_tag        : H_mk in0_mk % PASTA_P = sp_mk_tag
  h_contract_nz   : sp_contract ≠ 0

/--
  **Theorem 6.1 (`TxAuth` A1 + R1 Soundness):**
  Any accepted `TxAuth` spend guarantees:
  1. If `in0_owner_pk ≠ 0`, then `H_pk in0_owner_sec 0 % PASTA_P = in0_owner_pk` (A1).
  2. If the spent note was created for `(pk, nkc)` (`sp_addr = H_addr pk nkc % p`),
     then either `(in0_owner_pk = pk ∧ sp_nk_commit = nkc)` or an exact collision
     `Collides2 H_addr in0_owner_pk sp_nk_commit pk nkc` (R1).
  3. The spent note is a contract note (`sp_contract ≠ 0`).
-/
theorem tx_auth_binds_address_and_secret
    {H_addr H_pk : Nat → Nat → Nat} {H_mk : Nat → Nat}
    (h : TxAuthAccepts H_addr H_pk H_mk)
    {pk nkc : Nat}
    (h_note_addr : h.sp_addr = H_addr pk nkc % PASTA_P) :
    (h.in0_owner_pk ≠ 0 → H_pk h.in0_owner_sec 0 % PASTA_P = h.in0_owner_pk) ∧
    ((h.in0_owner_pk = pk ∧ h.sp_nk_commit = nkc) ∨
      Collides2 H_addr h.in0_owner_pk h.sp_nk_commit pk nkc) ∧
    h.sp_contract ≠ 0 := by
  refine ⟨?_, ?_, h.h_contract_nz⟩
  · intro hpk_nz
    have hmul := h.h_pk_nonzero_mul
    have hbeq : (h.in0_owner_pk == 0) = false := beq_false_of_ne hpk_nz
    simp only [hbeq, Bool.false_eq_true, ite_false, Nat.one_mul, Nat.mod_mod] at hmul
    have hcomp_lt : H_pk h.in0_owner_sec 0 % PASTA_P < PASTA_P := Nat.mod_lt _ pasta_p_pos
    have hpk_lt : h.in0_owner_pk < PASTA_P := h.h_pk_lt
    by_cases hge : h.in0_owner_pk ≤ H_pk h.in0_owner_sec 0 % PASTA_P
    · have h1 : H_pk h.in0_owner_sec 0 % PASTA_P + PASTA_P - h.in0_owner_pk =
          (H_pk h.in0_owner_sec 0 % PASTA_P - h.in0_owner_pk) + PASTA_P := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmul
      omega
    · have hlt : H_pk h.in0_owner_sec 0 % PASTA_P + PASTA_P - h.in0_owner_pk < PASTA_P := by omega
      rw [Nat.mod_eq_of_lt hlt] at hmul
      omega
  · have heq : H_addr h.in0_owner_pk h.sp_nk_commit % PASTA_P = H_addr pk nkc % PASTA_P := by
      rw [h.h_addr_eq, h_note_addr]
    exact eq2_or_collides2 H_addr heq

-- ============================================================================
-- 2. `seal_outputs` (P1 + Finding 1 + Issuer-State Non-Forgeability)
-- ============================================================================

/-- One output slot sealed by `seal_outputs` (`crates/cmyk-tx/src/lib.rs:931`). -/
structure SealedSlot (H_rho : Nat → Nat) (issuer_state_contract : Nat) where
  out       : CoinFields
  slot_idx  : Nat
  mk_source : Nat
  rho       : Nat
  h_can     : out.canonical
  h_no_iss  : out.contract ≠ issuer_state_contract
  h_plain_s : ((if out.contract == 0 then 1 else 0) * out.state) % PASTA_P = 0
  h_plain_p : ((if out.contract == 0 then 1 else 0) * out.params_hash) % PASTA_P = 0
  h_rho_def : rho = (H_rho mk_source % PASTA_P + slot_idx) % PASTA_P

/--
  **Theorem 6.2 (`seal_outputs` Plain Canonicalization — Finding 1):**
  For any output slot sealed by `seal_outputs`, `out.contract = 0` forces
  exact `out.state = 0 ∧ out.params_hash = 0` (i.e. `PlainCanonical out`),
  and `out.contract ≠ issuer_state_contract`.
-/
theorem seal_slot_plain_canonical
    {H_rho : Nat → Nat} {isc : Nat} (s : SealedSlot H_rho isc) :
    PlainCanonical s.out ∧ s.out.contract ≠ isc := by
  refine ⟨?_, s.h_no_iss⟩
  intro hc0
  have ⟨_, _, _, hst, _, hph⟩ := s.h_can
  have hs := s.h_plain_s
  have hp := s.h_plain_p
  simp only [hc0, beq_self_eq_true, ite_true, Nat.one_mul,
             Nat.mod_eq_of_lt hst, Nat.mod_eq_of_lt hph] at hs hp
  exact ⟨hs, hp⟩

/--
  **Theorem 6.3 (`seal_outputs` Derived `rho` Distinctness — P1):**
  Two outputs derived from the same secret `mk` at distinct slot indices
  `i ≠ j` with `i < PASTA_P` and `j < PASTA_P` always have distinct `rho` values.
-/
theorem seal_outputs_rho_distinct
    {H_rho : Nat → Nat} {mk i j : Nat}
    (hi : i < PASTA_P) (hj : j < PASTA_P) (hne : i ≠ j) :
    (H_rho mk % PASTA_P + i) % PASTA_P ≠ (H_rho mk % PASTA_P + j) % PASTA_P := by
  intro heq
  have hb : H_rho mk % PASTA_P < PASTA_P := Nat.mod_lt _ pasta_p_pos
  have hcase_i : (H_rho mk % PASTA_P + i) % PASTA_P = H_rho mk % PASTA_P + i ∨
                 (H_rho mk % PASTA_P + i) % PASTA_P + PASTA_P = H_rho mk % PASTA_P + i := by
    by_cases h : H_rho mk % PASTA_P + i < PASTA_P
    · left; exact Nat.mod_eq_of_lt h
    · right
      have h1 : H_rho mk % PASTA_P + i = (H_rho mk % PASTA_P + i - PASTA_P) + PASTA_P := by omega
      have h2 : (H_rho mk % PASTA_P + i) % PASTA_P = H_rho mk % PASTA_P + i - PASTA_P := by
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      omega
  have hcase_j : (H_rho mk % PASTA_P + j) % PASTA_P = H_rho mk % PASTA_P + j ∨
                 (H_rho mk % PASTA_P + j) % PASTA_P + PASTA_P = H_rho mk % PASTA_P + j := by
    by_cases h : H_rho mk % PASTA_P + j < PASTA_P
    · left; exact Nat.mod_eq_of_lt h
    · right
      have h1 : H_rho mk % PASTA_P + j = (H_rho mk % PASTA_P + j - PASTA_P) + PASTA_P := by omega
      have h2 : (H_rho mk % PASTA_P + j) % PASTA_P = H_rho mk % PASTA_P + j - PASTA_P := by
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      omega
  cases hcase_i with
  | inl hi1 =>
    cases hcase_j with
    | inl hj1 => omega
    | inr hj2 => omega
  | inr hi2 =>
    cases hcase_j with
    | inl hj1 => omega
    | inr hj2 => omega

-- ============================================================================
-- 3. `TxMint` (Step 11) — Turnstile Supply Cap & Multi-Mint Induction
-- ============================================================================

/-- Circuit constraints enforced by `TxMint` (`crates/cmyk-tx/src/lib.rs:1085`). -/
structure TxMintAccepts
    (H_addr H_pk : Nat → Nat → Nat)
    (H_rho : Nat → Nat)
    (H_asset : Nat → Nat → Nat → Nat → Nat)
    (issuer_state_contract : Nat) where
  minted_before  : Nat
  amount         : Nat
  supply_cap     : Nat
  minted_after   : Nat
  headroom       : Nat
  issuer_secret  : Nat
  nk_commit      : Nat
  salt           : Nat
  genesis_epoch  : Nat
  state_mk       : Nat
  sp_asset       : Nat
  sp_addr        : Nat
  mint_out       : CoinFields
  mint_rho       : Nat
  next_state_rho : Nat
  -- 64-bit range checks (`enforce_le::<64>`)
  h_mb64         : minted_before < TWO_64
  h_amt64        : amount < TWO_64
  h_amt_nz       : amount ≠ 0
  h_cap64        : supply_cap < TWO_64
  h_ma64         : minted_after < TWO_64
  h_hr64         : headroom < TWO_64
  -- Field equations
  h_ma_eq        : minted_after = (minted_before + amount) % PASTA_P
  h_hr_eq        : headroom = (supply_cap + PASTA_P - minted_after) % PASTA_P
  -- Authority & canonical asset ID
  h_asset_eq     : sp_asset = H_asset (H_pk issuer_secret 0 % PASTA_P) supply_cap salt genesis_epoch % PASTA_P
  h_addr_eq      : sp_addr = H_addr (H_pk issuer_secret 0 % PASTA_P) nk_commit % PASTA_P
  -- Output 1 canonicalization & issuer-state non-forgeability (aligned with `seal_outputs` & `opening.rs`)
  h_mint_can     : mint_out.canonical
  h_mint_no_iss  : mint_out.contract ≠ issuer_state_contract
  h_mint_plain_s : ((if mint_out.contract == 0 then 1 else 0) * mint_out.state) % PASTA_P = 0
  h_mint_plain_p : ((if mint_out.contract == 0 then 1 else 0) * mint_out.params_hash) % PASTA_P = 0
  -- P1 derived rhos
  h_mrho_eq      : mint_rho = H_rho state_mk % PASTA_P
  h_nrho_eq      : next_state_rho = (mint_rho + 1) % PASTA_P

/--
  **Theorem 6.4 (`TxMint` Turnstile, Plain-Canonical & Distinct-`rho` Soundness):**
  From the `F_p` range-checked `TxMint` constraints, derives exact `Nat` invariants:
  - `0 < amount`,
  - `minted_before + amount = minted_after` (no modular wraparound),
  - `minted_after ≤ supply_cap` (turnstile supply cap cannot be bypassed),
  - `mint_rho ≠ next_state_rho`,
  - `PlainCanonical mint_out` and `mint_out.contract ≠ issuer_state_contract`.
-/
theorem tx_mint_turnstile_sound
    {H_addr H_pk : Nat → Nat → Nat} {H_rho : Nat → Nat}
    {H_asset : Nat → Nat → Nat → Nat → Nat} {isc : Nat}
    (m : TxMintAccepts H_addr H_pk H_rho H_asset isc) :
    0 < m.amount ∧
    m.minted_before + m.amount = m.minted_after ∧
    m.minted_after ≤ m.supply_cap ∧
    m.mint_rho ≠ m.next_state_rho ∧
    PlainCanonical m.mint_out ∧
    m.mint_out.contract ≠ isc := by
  have h4 := four_u64_lt_pasta_p
  have h1p := one_lt_pasta_p
  have hmb := m.h_mb64
  have hamt := m.h_amt64
  have hamt_nz := m.h_amt_nz
  have hcap := m.h_cap64
  have hma := m.h_ma64
  have hhr64 := m.h_hr64
  have hma_lt : m.minted_before + m.amount < PASTA_P := by omega
  have hma_nat : m.minted_after = m.minted_before + m.amount := by
    rw [m.h_ma_eq, Nat.mod_eq_of_lt hma_lt]
  have hcap_le : m.minted_after ≤ m.supply_cap := by
    by_cases hle : m.minted_after ≤ m.supply_cap
    · exact hle
    · have hgt : m.supply_cap < m.minted_after := Nat.lt_of_not_le hle
      have hlt_p : m.supply_cap + PASTA_P - m.minted_after < PASTA_P := by omega
      have hhr := m.h_hr_eq
      rw [Nat.mod_eq_of_lt hlt_p] at hhr
      omega
  have hrho_ne : m.mint_rho ≠ m.next_state_rho := by
    rw [m.h_nrho_eq, m.h_mrho_eq]
    have h0 : H_rho m.state_mk % PASTA_P = (H_rho m.state_mk % PASTA_P + 0) % PASTA_P := by
      rw [Nat.add_zero, Nat.mod_mod]
    have hd := seal_outputs_rho_distinct (H_rho := H_rho) (mk := m.state_mk) pasta_p_pos h1p (by decide)
    rw [← h0] at hd
    exact hd
  have hplain : PlainCanonical m.mint_out := by
    intro hc0
    have ⟨_, _, _, hst, _, hph⟩ := m.h_mint_can
    have hs := m.h_mint_plain_s
    have hp := m.h_mint_plain_p
    simp only [hc0, beq_self_eq_true, ite_true, Nat.one_mul,
               Nat.mod_eq_of_lt hst, Nat.mod_eq_of_lt hph] at hs hp
    exact ⟨hs, hp⟩
  exact ⟨by omega, hma_nat.symm, hcap_le, hrho_ne, hplain, m.h_mint_no_iss⟩

/-- Inductive chain of `TxMint` state transitions for a fixed `supply_cap`. -/
inductive MintChain (supply_cap : Nat) : Nat → Nat → List Nat → Prop where
  | nil {m : Nat} (hle : m ≤ supply_cap) : MintChain supply_cap m m []
  | cons {m0 m1 m_end amt : Nat} {amts : List Nat}
      (h_pos : 0 < amt)
      (h_add : m0 + amt = m1)
      (h_cap : m1 ≤ supply_cap)
      (rest  : MintChain supply_cap m1 m_end amts) :
      MintChain supply_cap m0 m_end (amt :: amts)

/--
  **Theorem 6.5 (Multi-Mint Supply Cap Preservation):**
  Across any chain of valid `TxMint` transitions starting at `m0`,
  `m0 + sumNat amounts = m_end ≤ supply_cap`.
-/
theorem tx_mint_chain_never_exceeds_cap
    {supply_cap m0 m_end : Nat} {amts : List Nat}
    (hc : MintChain supply_cap m0 m_end amts) :
    m0 + Cmyk.Conservation.sumNat amts = m_end ∧ m_end ≤ supply_cap := by
  induction hc with
  | nil hle =>
    exact ⟨by simp [Cmyk.Conservation.sumNat], hle⟩
  | @cons m0 m1 m_end amt rest_amts _ h_add _ _ ih =>
    have ⟨hsum, hcap⟩ := ih
    refine ⟨?_, hcap⟩
    simp only [Cmyk.Conservation.sumNat]
    omega

-- ============================================================================
-- 4. `TxMergeSeal` (Step 25) — In-Place Merge Conservation & Plain Canonicalization
-- ============================================================================

/-- Circuit constraints enforced by `TxMergeSeal` (`crates/cmyk-tx/src/lib.rs:1989`). -/
structure TxMergeSealAccepts where
  count       : Nat
  total_in    : Nat
  fee_amount  : Nat
  out_val     : Nat
  asset       : Nat
  fee_asset   : Nat
  out_state   : Nat
  out_contract : Nat
  out_params  : Nat
  h_cnt_ne0   : count ≠ 0
  h_cnt_ne1   : count ≠ 1
  h_tot64     : total_in < TWO_64
  h_fee64     : fee_amount < TWO_64
  h_out64     : out_val < TWO_64
  h_out_eq    : out_val = (total_in + PASTA_P - fee_amount) % PASTA_P
  h_fasset_eq : fee_asset = (if fee_amount == 0 then 0 else asset)
  h_plain     : out_state = 0 ∧ out_contract = 0 ∧ out_params = 0

/--
  **Theorem 6.6 (`TxMergeSeal` Conservation & Canonical Output Soundness):**
  From the `F_p` range-checked `TxMergeSeal` constraints, derives exact `Nat`
  conservation `out_val + fee_amount = total_in`, `fee_amount ≤ total_in`,
  `2 ≤ count`, and canonical plain output (`state = contract = params = 0`).
-/
theorem tx_merge_seal_conserves_value (m : TxMergeSealAccepts) :
    2 ≤ m.count ∧
    m.fee_amount ≤ m.total_in ∧
    m.out_val + m.fee_amount = m.total_in ∧
    (m.out_state = 0 ∧ m.out_contract = 0 ∧ m.out_params = 0) := by
  have h4 := four_u64_lt_pasta_p
  have htot := m.h_tot64
  have hfee := m.h_fee64
  have hout64 := m.h_out64
  have hcnt : 2 ≤ m.count := by
    have := m.h_cnt_ne0
    have := m.h_cnt_ne1
    omega
  have hfee_le : m.fee_amount ≤ m.total_in := by
    by_cases hle : m.fee_amount ≤ m.total_in
    · exact hle
    · have hgt : m.total_in < m.fee_amount := Nat.lt_of_not_le hle
      have hlt_p : m.total_in + PASTA_P - m.fee_amount < PASTA_P := by omega
      have hout := m.h_out_eq
      rw [Nat.mod_eq_of_lt hlt_p] at hout
      omega
  have hbal : m.out_val + m.fee_amount = m.total_in := by
    have hout := m.h_out_eq
    have h1 : m.total_in + PASTA_P - m.fee_amount = (m.total_in - m.fee_amount) + PASTA_P := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hout
    omega
  exact ⟨hcnt, hfee_le, hbal, m.h_plain⟩

end Cmyk.TxSteps
