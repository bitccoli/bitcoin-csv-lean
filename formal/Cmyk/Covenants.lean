/-
  Cmyk.Covenants — Theorem 5 from `plans/02b-cmyk-spec.md §5`:
  Bytecode-level Covenant Payout Safety, Whole-Transaction R1/R2 Composition,
  Field-Level Rate Soundness, and Native `TxSha256Htlc` Acceptance.

  Addresses all review findings (C2, Findings 1, 2, 4, 5):
  1. Exact tuple-bound collisions (`Collides2`, `Collides3`) on canonical `Fp`
     inputs instead of existential domain collisions (Finding 2).
  2. Field-level `Fp` multiplication + 128-bit `LE` rate derivation for
     `PARTIAL_OFFER` from 64-bit parameter bounds (Finding 4).
  3. Every template theorem derives payout safety directly from small-step
     bytecode execution `VmAccepts H2 H3 <prog> ctx wit` (Finding 5), composed
     with `FullTx` disjoint dual-spend views (`in0View`, `in1View`),
     `TwoAssetBalance` conservation, and `seal_outputs` plain-output
     canonicalization (`contract = 0 → state = 0 ∧ params_hash = 0`, Finding 1).
-/

import Cmyk.Field
import Cmyk.Conservation
import Cmyk.Vm

namespace Cmyk.Covenants

open Cmyk.Vm

-- ============================================================================
-- 0. Exact Tuple-Bound Collision Primitives (Finding 2)
-- ============================================================================

/-- Exact 2-input collision between two specific canonical `Fp` pairs under `H2`. -/
def Collides2 (H2 : Nat → Nat → Nat) (a1 b1 a2 b2 : Nat) : Prop :=
  (a1 ≠ a2 ∨ b1 ≠ b2) ∧ H2 a1 b1 % PASTA_P = H2 a2 b2 % PASTA_P

/-- Exact 3-input collision between two specific canonical `Fp` triples under `H3`. -/
def Collides3 (H3 : Nat → Nat → Nat → Nat) (a1 b1 c1 a2 b2 c2 : Nat) : Prop :=
  (a1 ≠ a2 ∨ b1 ≠ b2 ∨ c1 ≠ c2) ∧ H3 a1 b1 c1 % PASTA_P = H3 a2 b2 c2 % PASTA_P

theorem eq2_or_collides2 (H2 : Nat → Nat → Nat) {a1 b1 a2 b2 : Nat}
    (heq : H2 a1 b1 % PASTA_P = H2 a2 b2 % PASTA_P) :
    (a1 = a2 ∧ b1 = b2) ∨ Collides2 H2 a1 b1 a2 b2 := by
  by_cases h1 : a1 = a2
  · by_cases h2 : b1 = b2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨Or.inr h2, heq⟩
  · exact Or.inr ⟨Or.inl h1, heq⟩

theorem eq3_or_collides3 (H3 : Nat → Nat → Nat → Nat) {a1 b1 c1 a2 b2 c2 : Nat}
    (heq : H3 a1 b1 c1 % PASTA_P = H3 a2 b2 c2 % PASTA_P) :
    (a1 = a2 ∧ b1 = b2 ∧ c1 = c2) ∨ Collides3 H3 a1 b1 c1 a2 b2 c2 := by
  by_cases h1 : a1 = a2
  · by_cases h2 : b1 = b2
    · by_cases h3 : c1 = c2
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨Or.inr (Or.inr h3), heq⟩
    · exact Or.inr ⟨Or.inr (Or.inl h2), heq⟩
  · exact Or.inr ⟨Or.inl h1, heq⟩

-- ============================================================================
-- 1. Whole-Transaction Model, Plain Canonicalization (Finding 1), R1 & R2
-- ============================================================================

/-- Whole CMYK transaction: both inputs, all 3 outputs, fee, and params for each input. -/
structure FullTx where
  epoch : Nat
  in0 : CoinFields
  in0_p0 : Nat
  in0_p1 : Nat
  in0_p2 : Nat
  in0_p3 : Nat
  in0_p4 : Nat
  in0_p5 : Nat
  in1 : CoinFields
  in1_p0 : Nat
  in1_p1 : Nat
  in1_p2 : Nat
  in1_p3 : Nat
  in1_p4 : Nat
  in1_p5 : Nat
  out0 : CoinFields
  out1 : CoinFields
  out2 : CoinFields
  fee : Nat

/-- R2 view for `in0` (`TxContract`): sees `tx.out0` and `tx.out1` (`tx.out2` masked). -/
def in0View (tx : FullTx) : TxCtx :=
  { epoch := tx.epoch, self := tx.in0,
    p0 := tx.in0_p0, p1 := tx.in0_p1, p2 := tx.in0_p2,
    p3 := tx.in0_p3, p4 := tx.in0_p4, p5 := tx.in0_p5,
    out0 := tx.out0, out1 := tx.out1 }

/-- R2 view for `in1` (`TxAuth1`): sees `tx.out2` as `out0`, with `out1 = zeroCoin`. -/
def in1View (tx : FullTx) : TxCtx :=
  { epoch := tx.epoch, self := tx.in1,
    p0 := tx.in1_p0, p1 := tx.in1_p1, p2 := tx.in1_p2,
    p3 := tx.in1_p3, p4 := tx.in1_p4, p5 := tx.in1_p5,
    out0 := tx.out2, out1 := zeroCoin }

/-- Plain-output canonicalization enforced by `seal_outputs` (Finding 1):
    any plain output (`contract = 0`) has `state = 0` and `params_hash = 0`. -/
def PlainCanonical (out : CoinFields) : Prop :=
  out.contract = 0 → out.state = 0 ∧ out.params_hash = 0

/-- Canonical payout safety predicate for a plain payout output. -/
def PlainPayoutSafe (out : CoinFields) (expected_addr expected_asset min_value : Nat) : Prop :=
  out.owner = expected_addr ∧
  out.asset = expected_asset ∧
  min_value ≤ out.value ∧
  out.contract = 0

/--
  **Theorem 5.0 (R1 + P1 + Finding 1 + Finding 2 — Exact Opening Safety):**
  If a payout satisfies `PlainPayoutSafe out (H_addr pk nkc % PASTA_P) asset min_val`
  and `PlainCanonical out`, then:
  1. `out.state = 0` and `out.params_hash = 0` (so the payee needs no builder-supplied
     opening fields beyond `(value, asset, addr)` and derived `rho_k = H_rho(mk_in) + k`).
  2. Any spend opening `out` with `(pk', nkc')` matching `H_addr pk' nkc' % PASTA_P = out.owner`
     either uses the exact keys `(pk' = pk ∧ nkc' = nkc)` or exhibits an exact collision
     `Collides2 H_addr pk' nkc' pk nkc`.
-/
theorem r1_payout_opening_binds_keys
    (H_addr : Nat → Nat → Nat)
    {out : CoinFields} {pk nkc pk' nkc' asset min_val : Nat}
    (hp : PlainPayoutSafe out (H_addr pk nkc % PASTA_P) asset min_val)
    (hcan : PlainCanonical out)
    (hopen : H_addr pk' nkc' % PASTA_P = out.owner) :
    (out.state = 0 ∧ out.params_hash = 0) ∧
    ((pk' = pk ∧ nkc' = nkc) ∨ Collides2 H_addr pk' nkc' pk nkc) := by
  have hst := hcan hp.2.2.2
  have heq : H_addr pk' nkc' % PASTA_P = H_addr pk nkc % PASTA_P := by rw [hopen, hp.1]
  exact ⟨hst, eq2_or_collides2 H_addr heq⟩

-- ============================================================================
-- 2. Bytecode-Level Template Proofs from `VmAccepts` (Findings 2, 4, 5)
-- ============================================================================

private theorem assert_mul_bool {a b : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : fpMul a b = 1) : a = 1 ∧ b = 1 :=
  fpMul_bool_eq_one ha hb h

/-- Fast O(1)-per-instruction symbolic execution over straight-line segments (stops at `LE`/`OR`/`SEL`/`ASSERT`).
    Uses `rw` on `exec_*_eq` so the kernel never unfolds `execFrom` inside continuation lambdas. -/
local macro "vm_run" "at" h:ident : tactic =>
  `(tactic| (
      repeat (
        (first
          | rw [exec_ldc_eq] at $h:ident
          | rw [exec_ldw_eq] at $h:ident
          | rw [exec_add_eq] at $h:ident
          | rw [exec_sub_eq] at $h:ident
          | rw [exec_mul_eq] at $h:ident
          | rw [exec_eq_eq] at $h:ident
          | rw [exec_iszero_eq] at $h:ident
          | rw [exec_h2_eq] at $h:ident
          | rw [exec_h3_eq] at $h:ident)
        dsimp only [ctxSlot, witSlot, Regs.get, Regs.set] at $h:ident)
      try dsimp only [ctxSlot, witSlot, Regs.get, Regs.set] at $h:ident))

/--
  **Theorem 5.1 (`offer.asm` Bytecode Payout Safety):**
  Any canonical context accepted by `offerProg` guarantees
  `PlainPayoutSafe ctx.out0 ctx.p0 ctx.p1 ctx.p2`.
-/
theorem offer_vm_payout_safe
    {H2 : Nat → Nat → Nat} {H3 : Nat → Nat → Nat → Nat}
    {ctx : TxCtx} {wit : Wit}
    (hcan : ctx.canonical)
    (hacc : VmAccepts H2 H3 offerProg ctx wit) :
    PlainPayoutSafe ctx.out0 ctx.p0 ctx.p1 ctx.p2 := by
  have ⟨_, _, hp0, hp1, hp2, _, _, _, ho0, _⟩ := hcan
  have ⟨ho0v, ho0a, ho0o, _, ho0c, _⟩ := ho0
  have ⟨r_fin, hrun⟩ := hacc
  rw [offerProg] at hrun
  vm_run at hrun
  have ⟨⟨hp2_128, hv_128⟩, hrun⟩ := exec_le hrun
  vm_run at hrun; vm_run at hp2_128; vm_run at hv_128
  have ⟨h1, _⟩ := exec_assert hrun; vm_run at h1
  simp only [Nat.zero_mod, Nat.mod_mod,
             Nat.mod_eq_of_lt hp0, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2,
             Nat.mod_eq_of_lt ho0v, Nat.mod_eq_of_lt ho0a, Nat.mod_eq_of_lt ho0o,
             Nat.mod_eq_of_lt ho0c] at h1 hp2_128 hv_128
  have hb_eq0 := fpEq_bool ctx.out0.owner ctx.p0
  have hb_eq1 := fpEq_bool ctx.out0.asset ctx.p1
  have hb_le  := fpLe128_bool ctx.p2 ctx.out0.value
  have hb_iz  := fpIsZero_bool ctx.out0.contract
  rw [mod_bool hb_eq0, mod_bool hb_eq1, mod_bool hb_le, mod_bool hb_iz] at h1
  have hb_m1 := fpMul_bool_closed hb_eq0 hb_eq1; rw [mod_bool hb_m1] at h1
  have hb_m2 := fpMul_bool_closed hb_m1 hb_le; rw [mod_bool hb_m2] at h1
  have hb_m3 := fpMul_bool_closed hb_m2 hb_iz; rw [mod_bool hb_m3] at h1
  have ⟨hm2, hiz⟩ := assert_mul_bool hb_m2 hb_iz h1
  have ⟨hm1, hle⟩ := assert_mul_bool hb_m1 hb_le hm2
  have ⟨heq0, heq1⟩ := assert_mul_bool hb_eq0 hb_eq1 hm1
  exact ⟨fpEq_eq_one_imp ho0o hp0 heq0,
         fpEq_eq_one_imp ho0a hp1 heq1,
         fpLe128_sound hp2_128 hv_128 hle,
         fpIsZero_eq_one_imp ho0c hiz⟩

/--
  **Theorem 5.2 (`offer_v2.asm` Bytecode Payout Safety):**
  Any canonical context accepted by `offerV2Prog` enforces boolean `ctx.p3 ∈ {0, 1}`
  and guarantees `PlainPayoutSafe` on `ctx.out0` (when `p3 = 0`) or `ctx.out1` (when `p3 = 1`).
-/
theorem offer_v2_vm_payout_safe
    {H2 : Nat → Nat → Nat} {H3 : Nat → Nat → Nat → Nat}
    {ctx : TxCtx} {wit : Wit}
    (hcan : ctx.canonical)
    (hacc : VmAccepts H2 H3 offerV2Prog ctx wit) :
    (ctx.p3 = 0 ∧ PlainPayoutSafe ctx.out0 ctx.p0 ctx.p1 ctx.p2) ∨
    (ctx.p3 = 1 ∧ PlainPayoutSafe ctx.out1 ctx.p0 ctx.p1 ctx.p2) := by
  have ⟨_, _, hp0, hp1, hp2, hp3, _, _, ho0, ho1⟩ := hcan
  have ⟨ho0v, ho0a, ho0o, _, ho0c, _⟩ := ho0
  have ⟨ho1v, ho1a, ho1o, _, ho1c, _⟩ := ho1
  have ⟨r_fin, hrun⟩ := hacc
  rw [offerV2Prog] at hrun
  vm_run at hrun
  by_cases hp3_0 : ctx.p3 = 0
  · have hc0 : ctx.p3 % PASTA_P % PASTA_P = 0 := by simp [hp3_0]
    have hrun := exec_sel_0 hrun hc0; vm_run at hrun
    have hrun := exec_sel_0 hrun hc0; vm_run at hrun
    have hrun := exec_sel_0 hrun hc0; vm_run at hrun
    have ⟨⟨hp2_128, hv_128⟩, hrun⟩ := exec_le hrun
    vm_run at hrun; vm_run at hp2_128; vm_run at hv_128
    have hrun := exec_sel_0 hrun hc0; vm_run at hrun
    have ⟨h1, _⟩ := exec_assert hrun; vm_run at h1
    simp only [Nat.zero_mod, Nat.mod_mod,
               Nat.mod_eq_of_lt hp0, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2,
               Nat.mod_eq_of_lt ho0v, Nat.mod_eq_of_lt ho0a, Nat.mod_eq_of_lt ho0o, Nat.mod_eq_of_lt ho0c] at h1 hp2_128 hv_128
    have hb0 := fpEq_bool ctx.out0.owner ctx.p0
    have hb1 := fpEq_bool ctx.out0.asset ctx.p1
    have hb2 := fpLe128_bool ctx.p2 ctx.out0.value
    have hb3 := fpIsZero_bool ctx.out0.contract
    rw [mod_bool hb0, mod_bool hb1, mod_bool hb2, mod_bool hb3] at h1
    have hm1 := fpMul_bool_closed hb0 hb1; rw [mod_bool hm1] at h1
    have hm2 := fpMul_bool_closed hm1 hb2; rw [mod_bool hm2] at h1
    have hm3 := fpMul_bool_closed hm2 hb3; rw [mod_bool hm3] at h1
    have ⟨h2, hiz⟩ := assert_mul_bool hm2 hb3 h1
    have ⟨h3, hle⟩ := assert_mul_bool hm1 hb2 h2
    have ⟨he0, he1⟩ := assert_mul_bool hb0 hb1 h3
    exact Or.inl ⟨hp3_0, fpEq_eq_one_imp ho0o hp0 he0, fpEq_eq_one_imp ho0a hp1 he1,
                  fpLe128_sound hp2_128 hv_128 hle, fpIsZero_eq_one_imp ho0c hiz⟩
  · by_cases hp3_1 : ctx.p3 = 1
    · have hc1 : ctx.p3 % PASTA_P % PASTA_P = 1 := by
        rw [hp3_1, Nat.mod_eq_of_lt one_lt_pasta_p, Nat.mod_eq_of_lt one_lt_pasta_p]
      have hrun := exec_sel_1 hrun hc1; vm_run at hrun
      have hrun := exec_sel_1 hrun hc1; vm_run at hrun
      have hrun := exec_sel_1 hrun hc1; vm_run at hrun
      have ⟨⟨hp2_128, hv_128⟩, hrun⟩ := exec_le hrun
      vm_run at hrun; vm_run at hp2_128; vm_run at hv_128
      have hrun := exec_sel_1 hrun hc1; vm_run at hrun
      have ⟨h1, _⟩ := exec_assert hrun; vm_run at h1
      simp only [Nat.zero_mod, Nat.mod_mod,
                 Nat.mod_eq_of_lt hp0, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2,
                 Nat.mod_eq_of_lt ho1v, Nat.mod_eq_of_lt ho1a, Nat.mod_eq_of_lt ho1o, Nat.mod_eq_of_lt ho1c] at h1 hp2_128 hv_128
      have hb0 := fpEq_bool ctx.out1.owner ctx.p0
      have hb1 := fpEq_bool ctx.out1.asset ctx.p1
      have hb2 := fpLe128_bool ctx.p2 ctx.out1.value
      have hb3 := fpIsZero_bool ctx.out1.contract
      rw [mod_bool hb0, mod_bool hb1, mod_bool hb2, mod_bool hb3] at h1
      have hm1 := fpMul_bool_closed hb0 hb1; rw [mod_bool hm1] at h1
      have hm2 := fpMul_bool_closed hm1 hb2; rw [mod_bool hm2] at h1
      have hm3 := fpMul_bool_closed hm2 hb3; rw [mod_bool hm3] at h1
      have ⟨h2, hiz⟩ := assert_mul_bool hm2 hb3 h1
      have ⟨h3, hle⟩ := assert_mul_bool hm1 hb2 h2
      have ⟨he0, he1⟩ := assert_mul_bool hb0 hb1 h3
      exact Or.inr ⟨hp3_1, fpEq_eq_one_imp ho1o hp0 he0, fpEq_eq_one_imp ho1a hp1 he1,
                    fpLe128_sound hp2_128 hv_128 hle, fpIsZero_eq_one_imp ho1c hiz⟩
    · have hne0 : ctx.p3 % PASTA_P % PASTA_P ≠ 0 := by
        rw [Nat.mod_eq_of_lt hp3, Nat.mod_eq_of_lt hp3]; exact hp3_0
      have hne1 : ctx.p3 % PASTA_P % PASTA_P ≠ 1 := by
        rw [Nat.mod_eq_of_lt hp3, Nat.mod_eq_of_lt hp3]; exact hp3_1
      exact False.elim (exec_sel_bad hrun hne0 hne1)

/--
  **Theorem 5.3 (`htlc.asm` Bytecode Payout Safety — Claim & Refund):**
  Any canonical context accepted by `htlcProg` enforces boolean `wit.w0 % p ∈ {0, 1}`:
  - Claim (`w0 % p = 1`): `H2 (w1 % p) 0 % p = p0` and `PlainPayoutSafe out0 p2 self.asset self.value`.
  - Refund (`w0 % p = 0`): `p1 ≤ epoch` and `PlainPayoutSafe out0 p3 self.asset self.value`.
-/
theorem htlc_vm_payout_safe
    {H2 : Nat → Nat → Nat} {H3 : Nat → Nat → Nat → Nat}
    {ctx : TxCtx} {wit : Wit}
    (hcan : ctx.canonical)
    (hacc : VmAccepts H2 H3 htlcProg ctx wit) :
    (wit.w0 % PASTA_P = 1 ∧
      H2 (wit.w1 % PASTA_P) 0 % PASTA_P = ctx.p0 ∧
      PlainPayoutSafe ctx.out0 ctx.p2 ctx.self.asset ctx.self.value) ∨
    (wit.w0 % PASTA_P = 0 ∧
      ctx.p1 ≤ ctx.epoch ∧
      PlainPayoutSafe ctx.out0 ctx.p3 ctx.self.asset ctx.self.value) := by
  have ⟨hepoch, hself, hp0, hp1, hp2, hp3, _, _, ho0, _⟩ := hcan
  have ⟨hsv, hsa, _, _, _, _⟩ := hself
  have ⟨ho0v, ho0a, ho0o, _, ho0c, _⟩ := ho0
  have ⟨r_fin, hrun⟩ := hacc
  rw [htlcProg] at hrun
  vm_run at hrun
  have ⟨⟨hp1_128, hep_128⟩, hrun⟩ := exec_le hrun
  vm_run at hrun; vm_run at hp1_128; vm_run at hep_128
  by_cases hw0_0 : wit.w0 % PASTA_P = 0
  · have hc0 : wit.w0 % PASTA_P % PASTA_P = 0 := by rw [Nat.mod_mod, hw0_0]
    have hrun := exec_sel_0 hrun hc0; vm_run at hrun
    have hrun := exec_sel_0 hrun hc0; vm_run at hrun
    have ⟨h1, _⟩ := exec_assert hrun; vm_run at h1
    simp only [Nat.zero_mod, Nat.mod_mod,
               Nat.mod_eq_of_lt hepoch, Nat.mod_eq_of_lt hsv, Nat.mod_eq_of_lt hsa,
               Nat.mod_eq_of_lt hp0, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hp3,
               Nat.mod_eq_of_lt ho0v, Nat.mod_eq_of_lt ho0a, Nat.mod_eq_of_lt ho0o, Nat.mod_eq_of_lt ho0c] at h1 hp1_128 hep_128
    have hb0 := fpLe128_bool ctx.p1 ctx.epoch
    have hb1 := fpEq_bool ctx.p3 ctx.out0.owner
    have hb2 := fpEq_bool ctx.out0.value ctx.self.value
    have hb3 := fpEq_bool ctx.out0.asset ctx.self.asset
    have hb4 := fpIsZero_bool ctx.out0.contract
    rw [mod_bool hb0, mod_bool hb1, mod_bool hb2, mod_bool hb3, mod_bool hb4] at h1
    have hm1 := fpMul_bool_closed hb0 hb1; rw [mod_bool hm1] at h1
    have hm2 := fpMul_bool_closed hm1 hb2; rw [mod_bool hm2] at h1
    have hm3 := fpMul_bool_closed hm2 hb3; rw [mod_bool hm3] at h1
    have hm4 := fpMul_bool_closed hm3 hb4; rw [mod_bool hm4] at h1
    have ⟨h3, hiz⟩ := assert_mul_bool hm3 hb4 h1
    have ⟨h2, has⟩ := assert_mul_bool hm2 hb3 h3
    have ⟨h1', hv⟩ := assert_mul_bool hm1 hb2 h2
    have ⟨hle, ho⟩ := assert_mul_bool hb0 hb1 h1'
    have hv_eq := fpEq_eq_one_imp ho0v hsv hv
    exact Or.inr ⟨hw0_0, fpLe128_sound hp1_128 hep_128 hle,
                  (fpEq_eq_one_imp hp3 ho0o ho).symm,
                  fpEq_eq_one_imp ho0a hsa has,
                  Nat.le_of_eq hv_eq.symm,
                  fpIsZero_eq_one_imp ho0c hiz⟩
  · by_cases hw0_1 : wit.w0 % PASTA_P = 1
    · have hc1 : wit.w0 % PASTA_P % PASTA_P = 1 := by rw [Nat.mod_mod, hw0_1]
      have hrun := exec_sel_1 hrun hc1; vm_run at hrun
      have hrun := exec_sel_1 hrun hc1; vm_run at hrun
      have ⟨h1, _⟩ := exec_assert hrun; vm_run at h1
      simp only [Nat.zero_mod, Nat.mod_mod,
                 Nat.mod_eq_of_lt hepoch, Nat.mod_eq_of_lt hsv, Nat.mod_eq_of_lt hsa,
                 Nat.mod_eq_of_lt hp0, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hp3,
                 Nat.mod_eq_of_lt ho0v, Nat.mod_eq_of_lt ho0a, Nat.mod_eq_of_lt ho0o, Nat.mod_eq_of_lt ho0c] at h1
      have hhash_lt : H2 (wit.w1 % PASTA_P) 0 % PASTA_P < PASTA_P := Nat.mod_lt _ pasta_p_pos
      have hb0 := fpEq_bool (H2 (wit.w1 % PASTA_P) 0 % PASTA_P) ctx.p0
      have hb1 := fpEq_bool ctx.p2 ctx.out0.owner
      have hb2 := fpEq_bool ctx.out0.value ctx.self.value
      have hb3 := fpEq_bool ctx.out0.asset ctx.self.asset
      have hb4 := fpIsZero_bool ctx.out0.contract
      rw [mod_bool hb0, mod_bool hb1, mod_bool hb2, mod_bool hb3, mod_bool hb4] at h1
      have hm1 := fpMul_bool_closed hb0 hb1; rw [mod_bool hm1] at h1
      have hm2 := fpMul_bool_closed hm1 hb2; rw [mod_bool hm2] at h1
      have hm3 := fpMul_bool_closed hm2 hb3; rw [mod_bool hm3] at h1
      have hm4 := fpMul_bool_closed hm3 hb4; rw [mod_bool hm4] at h1
      have ⟨h3, hiz⟩ := assert_mul_bool hm3 hb4 h1
      have ⟨h2, has⟩ := assert_mul_bool hm2 hb3 h3
      have ⟨h1', hv⟩ := assert_mul_bool hm1 hb2 h2
      have ⟨hh, ho⟩ := assert_mul_bool hb0 hb1 h1'
      have hv_eq := fpEq_eq_one_imp ho0v hsv hv
      exact Or.inl ⟨hw0_1, fpEq_eq_one_imp hhash_lt hp0 hh,
                    (fpEq_eq_one_imp hp2 ho0o ho).symm,
                    fpEq_eq_one_imp ho0a hsa has,
                    Nat.le_of_eq hv_eq.symm,
                    fpIsZero_eq_one_imp ho0c hiz⟩
    · have hne0 : wit.w0 % PASTA_P % PASTA_P ≠ 0 := by rw [Nat.mod_mod]; exact hw0_0
      have hne1 : wit.w0 % PASTA_P % PASTA_P ≠ 1 := by rw [Nat.mod_mod]; exact hw0_1
      exact False.elim (exec_sel_bad hrun hne0 hne1)

/--
  **Theorem 5.4 (`royalty.asm` Bytecode Persistence & Payout Safety):**
  Any canonical context accepted by `royaltyProg` preserves the NFT's
  `(contract, params_hash, asset, value)` in `out0` and guarantees
  `PlainPayoutSafe ctx.out1 ctx.p0 ctx.p2 ctx.p1`.
-/
theorem royalty_vm_payout_and_persistence_safe
    {H2 : Nat → Nat → Nat} {H3 : Nat → Nat → Nat → Nat}
    {ctx : TxCtx} {wit : Wit}
    (hcan : ctx.canonical)
    (hacc : VmAccepts H2 H3 royaltyProg ctx wit) :
    (ctx.out0.contract = ctx.self.contract ∧
     ctx.out0.params_hash = ctx.self.params_hash ∧
     ctx.out0.asset = ctx.self.asset ∧
     ctx.out0.value = ctx.self.value) ∧
    PlainPayoutSafe ctx.out1 ctx.p0 ctx.p2 ctx.p1 := by
  have ⟨_, hself, hp0, hp1, hp2, _, _, _, ho0, ho1⟩ := hcan
  have ⟨hsv, hsa, _, _, hsc, hsp⟩ := hself
  have ⟨ho0v, ho0a, _, _, ho0c, ho0p⟩ := ho0
  have ⟨ho1v, ho1a, ho1o, _, ho1c, _⟩ := ho1
  have ⟨r_fin, hrun⟩ := hacc
  rw [royaltyProg] at hrun
  vm_run at hrun
  have ⟨⟨hp1_128, hv1_128⟩, hrun⟩ := exec_le hrun
  vm_run at hrun; vm_run at hp1_128; vm_run at hv1_128
  have ⟨h1, _⟩ := exec_assert hrun; vm_run at h1
  simp only [Nat.zero_mod, Nat.mod_mod,
             Nat.mod_eq_of_lt hsv, Nat.mod_eq_of_lt hsa, Nat.mod_eq_of_lt hsc, Nat.mod_eq_of_lt hsp,
             Nat.mod_eq_of_lt hp0, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2,
             Nat.mod_eq_of_lt ho0v, Nat.mod_eq_of_lt ho0a, Nat.mod_eq_of_lt ho0c, Nat.mod_eq_of_lt ho0p,
             Nat.mod_eq_of_lt ho1v, Nat.mod_eq_of_lt ho1a, Nat.mod_eq_of_lt ho1o, Nat.mod_eq_of_lt ho1c] at h1 hp1_128 hv1_128
  have hb0 := fpEq_bool ctx.out0.contract ctx.self.contract
  have hb1 := fpEq_bool ctx.out0.params_hash ctx.self.params_hash
  have hb2 := fpEq_bool ctx.out0.asset ctx.self.asset
  have hb3 := fpEq_bool ctx.out0.value ctx.self.value
  have hb4 := fpEq_bool ctx.out1.owner ctx.p0
  have hb5 := fpEq_bool ctx.out1.asset ctx.p2
  have hb6 := fpLe128_bool ctx.p1 ctx.out1.value
  have hb7 := fpIsZero_bool ctx.out1.contract
  rw [mod_bool hb0, mod_bool hb1, mod_bool hb2, mod_bool hb3,
      mod_bool hb4, mod_bool hb5, mod_bool hb6, mod_bool hb7] at h1
  have hm1 := fpMul_bool_closed hb0 hb1; rw [mod_bool hm1] at h1
  have hm2 := fpMul_bool_closed hm1 hb2; rw [mod_bool hm2] at h1
  have hm3 := fpMul_bool_closed hm2 hb3; rw [mod_bool hm3] at h1
  have hm4 := fpMul_bool_closed hm3 hb4; rw [mod_bool hm4] at h1
  have hm5 := fpMul_bool_closed hm4 hb5; rw [mod_bool hm5] at h1
  have hm6 := fpMul_bool_closed hm5 hb6; rw [mod_bool hm6] at h1
  have hm7 := fpMul_bool_closed hm6 hb7; rw [mod_bool hm7] at h1
  have ⟨h6, hiz⟩ := assert_mul_bool hm6 hb7 h1
  have ⟨h5, hle⟩ := assert_mul_bool hm5 hb6 h6
  have ⟨h4, ha1⟩ := assert_mul_bool hm4 hb5 h5
  have ⟨h3, ho1'⟩ := assert_mul_bool hm3 hb4 h4
  have ⟨h2, hv0⟩ := assert_mul_bool hm2 hb3 h3
  have ⟨h1', ha0⟩ := assert_mul_bool hm1 hb2 h2
  have ⟨hc0, hp0'⟩ := assert_mul_bool hb0 hb1 h1'
  exact ⟨⟨fpEq_eq_one_imp ho0c hsc hc0, fpEq_eq_one_imp ho0p hsp hp0',
          fpEq_eq_one_imp ho0a hsa ha0, fpEq_eq_one_imp ho0v hsv hv0⟩,
         ⟨fpEq_eq_one_imp ho1o hp0 ho1', fpEq_eq_one_imp ho1a hp2 ha1,
          fpLe128_sound hp1_128 hv1_128 hle, fpIsZero_eq_one_imp ho1c hiz⟩⟩

/--
  **Theorem 5.5 (`partial_offer.asm` Bytecode Safety — Findings 2, 4, 5):**
  From `VmAccepts H2 H3 partialOfferProg ctx wit`:
  - `hsv64`, `ho064` (`self.value, out0.value < 2^64`) are circuit-enforced by
    `enforce_conservation` (`TwoAssetBalance`).
  - `hp264`, `hp364` (`p2, p3 < 2^64`) are maker-side `u64` rate-parameter bounds
    (enforced at offer creation by `cmyk_tx::partial_offer_params`, since
    `partial_offer.asm` fills all 32 VM slots and does not re-range-check `p2, p3`).
  Derives:
  1. Exact `Nat` rate inequality `(self.value - out1.value) * p2 ≤ out0.value * p3`
     directly from the VM's `F_p` multiplication and 128-bit `LE` check (Finding 4).
  2. Either `PlainPayoutSafe ctx.out0 maker wanted_asset 0` AND continuation
     preservation (`out1.value > 0 → contract, asset, owner, params_hash preserved`),
     OR an exact tuple-bound `Collides3 H3` collision (Finding 2).
-/
theorem partial_offer_vm_payout_and_continuation_safe
    {H2 : Nat → Nat → Nat} {H3 : Nat → Nat → Nat → Nat}
    {ctx : TxCtx} {wit : Wit}
    {maker_addr wanted_asset offer_cid offered_asset cont_addr : Nat}
    (hcan : ctx.canonical)
    (hsv64 : ctx.self.value < TWO_64)
    (ho064 : ctx.out0.value < TWO_64)
    (hp264 : ctx.p2 < TWO_64)
    (hp364 : ctx.p3 < TWO_64)
    (hp0_def : ctx.p0 = H3 maker_addr wanted_asset 0 % PASTA_P)
    (hp1_def : ctx.p1 = H3 offer_cid offered_asset cont_addr % PASTA_P)
    (hacc : VmAccepts H2 H3 partialOfferProg ctx wit) :
    (ctx.out1.value ≤ ctx.self.value ∧
     (ctx.self.value - ctx.out1.value) * ctx.p2 ≤ ctx.out0.value * ctx.p3) ∧
    ((PlainPayoutSafe ctx.out0 maker_addr wanted_asset 0 ∧
      (ctx.out1.value > 0 →
        ctx.out1.contract = offer_cid ∧
        ctx.out1.asset = offered_asset ∧
        ctx.out1.owner = cont_addr ∧
        ctx.out1.params_hash = ctx.self.params_hash)) ∨
     Collides3 H3 ctx.out0.owner ctx.out0.asset ctx.out0.contract maker_addr wanted_asset 0 ∨
     Collides3 H3 ctx.out1.contract ctx.out1.asset ctx.out1.owner offer_cid offered_asset cont_addr) := by
  have ⟨_, hself, hp0, hp1, hp2, hp3, _, _, ho0, ho1⟩ := hcan
  have ⟨hsv, _, _, _, _, hsp⟩ := hself
  have ⟨ho0v, ho0a, ho0o, _, ho0c, _⟩ := ho0
  have ⟨ho1v, ho1a, ho1o, _, ho1c, ho1p⟩ := ho1
  have ⟨r_fin, hrun⟩ := hacc
  rw [partialOfferProg] at hrun
  vm_run at hrun
  have ⟨⟨ho1_128, hsv_128⟩, hrun⟩ := exec_le hrun
  vm_run at hrun; vm_run at ho1_128; vm_run at hsv_128
  have ⟨_, hrun⟩ := exec_le hrun; vm_run at hrun
  have hrun := exec_or hrun; vm_run at hrun
  have ⟨h1, _⟩ := exec_assert hrun; vm_run at h1
  simp only [Nat.zero_mod, Nat.mod_mod,
             Nat.mod_eq_of_lt hsv, Nat.mod_eq_of_lt hsp,
             Nat.mod_eq_of_lt hp0, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hp3,
             Nat.mod_eq_of_lt ho0v, Nat.mod_eq_of_lt ho0a, Nat.mod_eq_of_lt ho0o, Nat.mod_eq_of_lt ho0c,
             Nat.mod_eq_of_lt ho1v, Nat.mod_eq_of_lt ho1a, Nat.mod_eq_of_lt ho1o, Nat.mod_eq_of_lt ho1c,
             Nat.mod_eq_of_lt ho1p] at h1 ho1_128 hsv_128
  have hb_h0 := fpEq_bool (H3 ctx.out0.owner ctx.out0.asset ctx.out0.contract % PASTA_P) ctx.p0
  have hb_le1 := fpLe128_bool ctx.out1.value ctx.self.value
  have hb_le2 := fpLe128_bool
    (fpMul (fpSub ctx.self.value ctx.out1.value % PASTA_P) ctx.p2 % PASTA_P)
    (fpMul ctx.out0.value ctx.p3 % PASTA_P)
  have hb_iz1 := fpIsZero_bool ctx.out1.value
  have hb_h1 := fpEq_bool (H3 ctx.out1.contract ctx.out1.asset ctx.out1.owner % PASTA_P) ctx.p1
  have hb_ph := fpEq_bool ctx.out1.params_hash ctx.self.params_hash
  have hm_cont := fpMul_bool_closed hb_h1 hb_ph
  have hb_or : (if (fpIsZero ctx.out1.value % PASTA_P == 1 ||
                    fpMul (fpEq (H3 ctx.out1.contract ctx.out1.asset ctx.out1.owner % PASTA_P) ctx.p1 % PASTA_P)
                          (fpEq ctx.out1.params_hash ctx.self.params_hash % PASTA_P) % PASTA_P == 1) = true
                then 1 else 0) = 0 ∨
               (if (fpIsZero ctx.out1.value % PASTA_P == 1 ||
                    fpMul (fpEq (H3 ctx.out1.contract ctx.out1.asset ctx.out1.owner % PASTA_P) ctx.p1 % PASTA_P)
                          (fpEq ctx.out1.params_hash ctx.self.params_hash % PASTA_P) % PASTA_P == 1) = true
                then 1 else 0) = 1 := by split <;> simp
  rw [mod_bool hb_h0, mod_bool hb_le1, mod_bool hb_le2, mod_bool hb_or] at h1
  have hm1 := fpMul_bool_closed hb_h0 hb_le1; rw [mod_bool hm1] at h1
  have hm2 := fpMul_bool_closed hm1 hb_le2; rw [mod_bool hm2] at h1
  have hm3 := fpMul_bool_closed hm2 hb_or; rw [mod_bool hm3] at h1
  have ⟨h2, hor1⟩ := assert_mul_bool hm2 hb_or h1
  have ⟨h3, hle2⟩ := assert_mul_bool hm1 hb_le2 h2
  have ⟨hh0, hle1⟩ := assert_mul_bool hb_h0 hb_le1 h3
  have hrem_le : ctx.out1.value ≤ ctx.self.value := fpLe128_sound ho1_128 hsv_128 hle1
  have hfill64 : ctx.self.value - ctx.out1.value < TWO_64 := by omega
  have hsub_eq : fpSub ctx.self.value ctx.out1.value = ctx.self.value - ctx.out1.value :=
    fpSub_eq_nat hsv hrem_le
  have h128p : TWO_128 < PASTA_P := two128_lt_pasta_p
  have hlhs128 : (ctx.self.value - ctx.out1.value) * ctx.p2 < TWO_128 := mul_u64_lt_two128 hfill64 hp264
  have hrhs128 : ctx.out0.value * ctx.p3 < TWO_128 := mul_u64_lt_two128 ho064 hp364
  have hlhs_mod : fpMul (fpSub ctx.self.value ctx.out1.value % PASTA_P) ctx.p2 % PASTA_P =
      (ctx.self.value - ctx.out1.value) * ctx.p2 := by
    rw [hsub_eq, Nat.mod_eq_of_lt (by omega : ctx.self.value - ctx.out1.value < PASTA_P)]
    simp only [fpMul, Nat.mod_eq_of_lt (Nat.lt_trans hlhs128 h128p)]
  have hrhs_mod : fpMul ctx.out0.value ctx.p3 % PASTA_P = ctx.out0.value * ctx.p3 := by
    simp only [fpMul, Nat.mod_eq_of_lt (Nat.lt_trans hrhs128 h128p)]
  rw [hlhs_mod, hrhs_mod] at hle2
  have hrate : (ctx.self.value - ctx.out1.value) * ctx.p2 ≤ ctx.out0.value * ctx.p3 :=
    fpLe128_sound hlhs128 hrhs128 hle2
  refine ⟨⟨hrem_le, hrate⟩, ?_⟩
  have hhash0_lt : H3 ctx.out0.owner ctx.out0.asset ctx.out0.contract % PASTA_P < PASTA_P :=
    Nat.mod_lt _ pasta_p_pos
  have heq_h0 : H3 ctx.out0.owner ctx.out0.asset ctx.out0.contract % PASTA_P =
      H3 maker_addr wanted_asset 0 % PASTA_P := by
    rw [← hp0_def]; exact fpEq_eq_one_imp hhash0_lt hp0 hh0
  cases eq3_or_collides3 H3 heq_h0 with
  | inr hcol0 => exact Or.inr (Or.inl hcol0)
  | inl h0_ok =>
    have ⟨ho, ha, hc⟩ := h0_ok
    by_cases hrem_z : ctx.out1.value = 0
    · refine Or.inl ⟨⟨ho, ha, Nat.zero_le _, hc⟩, ?_⟩
      intro hpos; omega
    · have hiz_z : fpIsZero ctx.out1.value = 0 := by
        simp only [fpIsZero, Nat.mod_eq_of_lt ho1v, beq_false_of_ne hrem_z, Bool.false_eq_true, ite_false]
      rw [mod_bool hb_iz1, mod_bool hb_h1, mod_bool hb_ph, mod_bool hm_cont, hiz_z] at hor1
      simp only [show (0 == 1) = false by decide, Bool.false_or] at hor1
      have hcont1 : fpMul (fpEq (H3 ctx.out1.contract ctx.out1.asset ctx.out1.owner % PASTA_P) ctx.p1)
                          (fpEq ctx.out1.params_hash ctx.self.params_hash) = 1 := by
        by_cases hc1 : fpMul (fpEq (H3 ctx.out1.contract ctx.out1.asset ctx.out1.owner % PASTA_P) ctx.p1)
                             (fpEq ctx.out1.params_hash ctx.self.params_hash) = 1
        · exact hc1
        · simp [beq_false_of_ne hc1] at hor1
      have ⟨hh1, hph⟩ := assert_mul_bool hb_h1 hb_ph hcont1
      have hhash1_lt : H3 ctx.out1.contract ctx.out1.asset ctx.out1.owner % PASTA_P < PASTA_P :=
        Nat.mod_lt _ pasta_p_pos
      have heq_h1 : H3 ctx.out1.contract ctx.out1.asset ctx.out1.owner % PASTA_P =
          H3 offer_cid offered_asset cont_addr % PASTA_P := by
        rw [← hp1_def]; exact fpEq_eq_one_imp hhash1_lt hp1 hh1
      cases eq3_or_collides3 H3 heq_h1 with
      | inr hcol1 => exact Or.inr (Or.inr hcol1)
      | inl h1_ok =>
        have ⟨hcid, hast, hown⟩ := h1_ok
        refine Or.inl ⟨⟨ho, ha, Nat.zero_le _, hc⟩, ?_⟩
        intro _
        exact ⟨hcid, hast, hown, fpEq_eq_one_imp ho1p hsp hph⟩

/--
  **Theorem 5.6 (`stream_v2.asm` Bytecode Safety — Findings 2, 4, 5):**
  From `VmAccepts H2 H3 streamV2Prog ctx wit` with 64-bit bounds, derives:
  - `self.state ≤ epoch`, `out0.value ≤ (epoch - self.state) * p1`,
    `out0.value + out1.value = self.value`, `out1.state = epoch`,
    `out1.params_hash = self.params_hash`, and
  - Either `(out1.owner = recipient ∧ out1.asset = stream_asset ∧ out1.contract = stream_cid)`
    OR an exact tuple collision `Collides3 H3 out1.owner out1.asset out1.contract recipient stream_asset stream_cid`.
-/
theorem stream_v2_vm_single_step_safe
    {H2 : Nat → Nat → Nat} {H3 : Nat → Nat → Nat → Nat}
    {ctx : TxCtx} {wit : Wit}
    {recipient_addr stream_asset stream_cid : Nat}
    (hcan : ctx.canonical)
    (hep64 : ctx.epoch < TWO_64)
    (hp164 : ctx.p1 < TWO_64)
    (ho064 : ctx.out0.value < TWO_64)
    (ho164 : ctx.out1.value < TWO_64)
    (hp0_def : ctx.p0 = H3 recipient_addr stream_asset stream_cid % PASTA_P)
    (hacc : VmAccepts H2 H3 streamV2Prog ctx wit) :
    (ctx.self.state ≤ ctx.epoch ∧
     ctx.out0.value ≤ (ctx.epoch - ctx.self.state) * ctx.p1 ∧
     ctx.out0.value + ctx.out1.value = ctx.self.value ∧
     ctx.out1.state = ctx.epoch ∧
     ctx.out1.params_hash = ctx.self.params_hash) ∧
    ((ctx.out1.owner = recipient_addr ∧
      ctx.out1.asset = stream_asset ∧
      ctx.out1.contract = stream_cid) ∨
     Collides3 H3 ctx.out1.owner ctx.out1.asset ctx.out1.contract recipient_addr stream_asset stream_cid) := by
  have ⟨hepoch, hself, hp0, hp1, _, _, _, _, ho0, ho1⟩ := hcan
  have ⟨hsv, _, _, hss, _, hsp⟩ := hself
  have ⟨ho0v, _, _, _, _, _⟩ := ho0
  have ⟨ho1v, ho1a, ho1o, ho1s, ho1c, ho1p⟩ := ho1
  have ⟨r_fin, hrun⟩ := hacc
  rw [streamV2Prog] at hrun
  vm_run at hrun
  have ⟨⟨hss_128, hep_128⟩, hrun⟩ := exec_le hrun
  vm_run at hrun; vm_run at hss_128; vm_run at hep_128
  have ⟨_, hrun⟩ := exec_le hrun; vm_run at hrun
  have ⟨h1, _⟩ := exec_assert hrun; vm_run at h1
  simp only [Nat.zero_mod, Nat.mod_mod,
             Nat.mod_eq_of_lt hepoch, Nat.mod_eq_of_lt hsv, Nat.mod_eq_of_lt hss, Nat.mod_eq_of_lt hsp,
             Nat.mod_eq_of_lt hp0, Nat.mod_eq_of_lt hp1,
             Nat.mod_eq_of_lt ho0v, Nat.mod_eq_of_lt ho1v, Nat.mod_eq_of_lt ho1a,
             Nat.mod_eq_of_lt ho1o, Nat.mod_eq_of_lt ho1s, Nat.mod_eq_of_lt ho1c, Nat.mod_eq_of_lt ho1p] at h1 hss_128 hep_128
  have hb0 := fpLe128_bool ctx.self.state ctx.epoch
  have hb1 := fpLe128_bool ctx.out0.value (fpMul (fpSub ctx.epoch ctx.self.state % PASTA_P) ctx.p1 % PASTA_P)
  have hb2 := fpEq_bool (fpAdd ctx.out0.value ctx.out1.value % PASTA_P) ctx.self.value
  have hb3 := fpEq_bool ctx.out1.state ctx.epoch
  have hb4 := fpEq_bool (H3 ctx.out1.owner ctx.out1.asset ctx.out1.contract % PASTA_P) ctx.p0
  have hb5 := fpEq_bool ctx.out1.params_hash ctx.self.params_hash
  rw [mod_bool hb0, mod_bool hb1, mod_bool hb2, mod_bool hb3, mod_bool hb4, mod_bool hb5] at h1
  have hm1 := fpMul_bool_closed hb0 hb1; rw [mod_bool hm1] at h1
  have hm2 := fpMul_bool_closed hm1 hb2; rw [mod_bool hm2] at h1
  have hm3 := fpMul_bool_closed hm2 hb3; rw [mod_bool hm3] at h1
  have hm4 := fpMul_bool_closed hm3 hb4; rw [mod_bool hm4] at h1
  have hm5 := fpMul_bool_closed hm4 hb5; rw [mod_bool hm5] at h1
  have ⟨h4, hph⟩ := assert_mul_bool hm4 hb5 h1
  have ⟨h3, hh0⟩ := assert_mul_bool hm3 hb4 h4
  have ⟨h2, hwm⟩ := assert_mul_bool hm2 hb3 h3
  have ⟨h1', hsum⟩ := assert_mul_bool hm1 hb2 h2
  have ⟨hle1, hle2⟩ := assert_mul_bool hb0 hb1 h1'
  have hep_ge : ctx.self.state ≤ ctx.epoch := fpLe128_sound hss_128 hep_128 hle1
  have helapsed64 : ctx.epoch - ctx.self.state < TWO_64 := by omega
  have hsub_eq : fpSub ctx.epoch ctx.self.state = ctx.epoch - ctx.self.state :=
    fpSub_eq_nat hepoch hep_ge
  have h128p : TWO_128 < PASTA_P := two128_lt_pasta_p
  have hcap128 : (ctx.epoch - ctx.self.state) * ctx.p1 < TWO_128 := mul_u64_lt_two128 helapsed64 hp164
  have hcap_mod : fpMul (fpSub ctx.epoch ctx.self.state % PASTA_P) ctx.p1 % PASTA_P =
      (ctx.epoch - ctx.self.state) * ctx.p1 := by
    rw [hsub_eq, Nat.mod_eq_of_lt (by omega : ctx.epoch - ctx.self.state < PASTA_P)]
    simp only [fpMul, Nat.mod_eq_of_lt (Nat.lt_trans hcap128 h128p)]
  rw [hcap_mod] at hle2
  have h4u64 := four_u64_lt_pasta_p
  have ho0_128 : ctx.out0.value < TWO_128 := by
    have : TWO_64 ≤ TWO_128 := by decide
    omega
  have hclaim_le : ctx.out0.value ≤ (ctx.epoch - ctx.self.state) * ctx.p1 :=
    fpLe128_sound ho0_128 hcap128 hle2
  have hadd_lt : ctx.out0.value + ctx.out1.value < PASTA_P := by omega
  have hadd_eq : fpAdd ctx.out0.value ctx.out1.value % PASTA_P = ctx.out0.value + ctx.out1.value := by
    rw [fpAdd_eq_nat hadd_lt, Nat.mod_eq_of_lt hadd_lt]
  rw [hadd_eq] at hsum
  have hno_div : ctx.out0.value + ctx.out1.value = ctx.self.value :=
    fpEq_eq_one_imp hadd_lt hsv hsum
  have hwm_eq : ctx.out1.state = ctx.epoch := fpEq_eq_one_imp ho1s hepoch hwm
  have hph_eq : ctx.out1.params_hash = ctx.self.params_hash := fpEq_eq_one_imp ho1p hsp hph
  have hhash_lt : H3 ctx.out1.owner ctx.out1.asset ctx.out1.contract % PASTA_P < PASTA_P :=
    Nat.mod_lt _ pasta_p_pos
  have heq_h0 : H3 ctx.out1.owner ctx.out1.asset ctx.out1.contract % PASTA_P =
      H3 recipient_addr stream_asset stream_cid % PASTA_P := by
    rw [← hp0_def]; exact fpEq_eq_one_imp hhash_lt hp0 hh0
  exact ⟨⟨hep_ge, hclaim_le, hno_div, hwm_eq, hph_eq⟩, eq3_or_collides3 H3 heq_h0⟩

-- ============================================================================
-- 3. Whole-Transaction Dual-Spend Composition & Native SHA-256 HTLC (Finding 5)
-- ============================================================================

/-- Links a `TwoAssetBalance` witness directly to the exact inputs, outputs, and fee of `tx`. -/
def TwoAssetBalanceForTx (tx : FullTx) (b : Cmyk.Conservation.TwoAssetBalance) : Prop :=
  b.in0_v = tx.in0.value ∧ b.in0_a = tx.in0.asset ∧
  b.in1_v = tx.in1.value ∧ b.in1_a = tx.in1.asset ∧
  b.o0_v  = tx.out0.value ∧ b.o0_a  = tx.out0.asset ∧
  b.o1_v  = tx.out1.value ∧ b.o1_a  = tx.out1.asset ∧
  b.o2_v  = tx.out2.value ∧ b.o2_a  = tx.out2.asset ∧
  b.fee   = tx.fee

/--
  **Theorem 5.7 (R2 Whole-Tx Dual-`OFFER` Disjoint Payouts + Linked Conservation):**
  Composes `VmAccepts ... offerProg (in0View tx) wit0`,
  `VmAccepts ... offerProg (in1View tx) wit1`, and `TwoAssetBalance` **tied directly to `tx`**
  (`TwoAssetBalanceForTx tx hbal`):
  - `in0`'s payout lands in `tx.out0` and `in1`'s payout lands in `tx.out2` (disjoint),
  - their combined value is at least `in0_p2 + in1_p2` (cannot share one output), and
  - exact `Nat` per-asset conservation holds over **`tx`'s own inputs, outputs, and fee**.
-/
theorem dual_offer_vm_disjoint_and_conserved
    {H2 : Nat → Nat → Nat} {H3 : Nat → Nat → Nat → Nat}
    {tx : FullTx} {wit0 wit1 : Wit}
    (hcan0 : (in0View tx).canonical)
    (hcan1 : (in1View tx).canonical)
    (hvm0 : VmAccepts H2 H3 offerProg (in0View tx) wit0)
    (hvm1 : VmAccepts H2 H3 offerProg (in1View tx) wit1)
    (hbal : Cmyk.Conservation.TwoAssetBalance)
    (hlink : TwoAssetBalanceForTx tx hbal) :
    PlainPayoutSafe tx.out0 tx.in0_p0 tx.in0_p1 tx.in0_p2 ∧
    PlainPayoutSafe tx.out2 tx.in1_p0 tx.in1_p1 tx.in1_p2 ∧
    tx.in0_p2 + tx.in1_p2 ≤ tx.out0.value + tx.out2.value ∧
    (∀ a, Cmyk.Conservation.valIf (tx.out0.asset == a) tx.out0.value +
          Cmyk.Conservation.valIf (tx.out1.asset == a) tx.out1.value +
          Cmyk.Conservation.valIf (tx.out2.asset == a) tx.out2.value +
          Cmyk.Conservation.valIf (tx.in0.asset == a) tx.fee =
          Cmyk.Conservation.valIf (tx.in0.asset == a) tx.in0.value +
          Cmyk.Conservation.valIf (tx.in1.asset == a) tx.in1.value) := by
  have hp0 := offer_vm_payout_safe hcan0 hvm0
  have hp1 := offer_vm_payout_safe hcan1 hvm1
  have hv0 : tx.in0_p2 ≤ tx.out0.value := hp0.2.2.1
  have hv1 : tx.in1_p2 ≤ tx.out2.value := hp1.2.2.1
  have ⟨hi0v, hi0a, hi1v, hi1a, ho0v, ho0a, ho1v, ho1a, ho2v, ho2a, hfee⟩ := hlink
  refine ⟨hp0, hp1, by omega, ?_⟩
  intro a
  have hc := Cmyk.Conservation.two_asset_conservation_sound hbal a
  rw [hi0v, hi0a, hi1v, hi1a, ho0v, ho0a, ho1v, ho1a, ho2v, ho2a, hfee] at hc
  exact hc

/--
  **Theorem 5.8 (R2 Dual-`STREAM_V2` Impossibility in `in1` — Bytecode-Derived):**
  Directly from `VmAccepts H2 H3 streamV2Prog (in1View tx) wit` (no hand-written
  premises), because `(in1View tx).out1 = zeroCoin` has `contract = 0 ≠ stream_cid`,
  any accepted `STREAM_V2` in `in1` must exhibit the exact collision
  `Collides3 H3 0 0 0 recipient_addr stream_asset stream_cid`.
-/
theorem r2_dual_stream_v2_vm_in1_impossible
    {H2 : Nat → Nat → Nat} {H3 : Nat → Nat → Nat → Nat}
    {tx : FullTx} {wit : Wit}
    {recipient_addr stream_asset stream_cid : Nat}
    (hcan1 : (in1View tx).canonical)
    (hep64 : tx.epoch < TWO_64)
    (hp164 : tx.in1_p1 < TWO_64)
    (ho264 : tx.out2.value < TWO_64)
    (hp0_def : tx.in1_p0 = H3 recipient_addr stream_asset stream_cid % PASTA_P)
    (hcid_nz : stream_cid ≠ 0)
    (hvm1 : VmAccepts H2 H3 streamV2Prog (in1View tx) wit) :
    Collides3 H3 0 0 0 recipient_addr stream_asset stream_cid := by
  have hz64 : (in1View tx).out1.value < TWO_64 := by change 0 < TWO_64; decide
  have ⟨_, hbind⟩ := stream_v2_vm_single_step_safe hcan1 hep64 hp164 ho264 hz64 hp0_def hvm1
  cases hbind with
  | inr hcol => exact hcol
  | inl hok =>
    have hc : 0 = stream_cid := hok.2.2
    exact absurd hc.symm hcid_nz

/-- Native `TxSha256Htlc` circuit acceptance model (`crates/cmyk-tx/src/lib.rs`, Step 19). -/
structure Sha256HtlcAccepts
    (SHA256 : List Nat → Nat × Nat)
    (tx : FullTx) (is_claim : Bool) (preimage : List Nat) (round : Nat) : Prop where
  h_claim  : is_claim = true → round = 64 ∧ SHA256 preimage = (tx.in0_p0, tx.in0_p1)
  h_refund : is_claim = false → tx.in0_p2 ≤ tx.epoch
  h_owner  : tx.out0.owner = (if is_claim then tx.in0_p3 else tx.in0_p4)
  h_value  : tx.out0.value = tx.in0.value
  h_asset  : tx.out0.asset = tx.in0.asset
  h_plain  : tx.out0.contract = 0
  h_canon  : PlainCanonical tx.out0

theorem sha256_htlc_accepts_safe
    {SHA256 : List Nat → Nat × Nat} {tx : FullTx} {is_claim : Bool} {preimage : List Nat} {round : Nat}
    (h : Sha256HtlcAccepts SHA256 tx is_claim preimage round) :
    (tx.out0.state = 0 ∧ tx.out0.params_hash = 0) ∧
    (if is_claim then
       round = 64 ∧ SHA256 preimage = (tx.in0_p0, tx.in0_p1) ∧
       PlainPayoutSafe tx.out0 tx.in0_p3 tx.in0.asset tx.in0.value
     else
       tx.in0_p2 ≤ tx.epoch ∧
       PlainPayoutSafe tx.out0 tx.in0_p4 tx.in0.asset tx.in0.value) := by
  have hst := h.h_canon h.h_plain
  refine ⟨hst, ?_⟩
  cases is_claim with
  | true =>
    have ⟨hr, hd⟩ := h.h_claim rfl
    have ho := h.h_owner
    simp only [ite_true] at ho ⊢
    exact ⟨hr, hd, ho, h.h_asset, Nat.le_of_eq h.h_value.symm, h.h_plain⟩
  | false =>
    have hexp := h.h_refund rfl
    have ho := h.h_owner
    simp only [Bool.false_eq_true, ite_false] at ho ⊢
    exact ⟨hexp, ho, h.h_asset, Nat.le_of_eq h.h_value.symm, h.h_plain⟩

-- ============================================================================
-- 4. Multi-Epoch `STREAM_V2` Inductive Cap Bound
-- ============================================================================

/-- Abstract linked chain of `STREAM_V2` claims tracking `(watermark_epoch, remaining_value)`. -/
inductive StreamV2Chain (rate : Nat) : Nat → Nat → Nat → Nat → List Nat → Prop where
  | nil (e v : Nat) : StreamV2Chain rate e v e v []
  | cons {e0 v0 e1 v1 e_end v_end claim : Nat} {claims : List Nat}
      (h_ge : e0 ≤ e1)
      (h_cap : claim ≤ (e1 - e0) * rate)
      (h_cons : claim + v1 = v0)
      (rest : StreamV2Chain rate e1 v1 e_end v_end claims) :
      StreamV2Chain rate e0 v0 e_end v_end (claim :: claims)

theorem stream_v2_chain_no_overclaim
    {rate e_start v_start e_end v_end : Nat} {claims : List Nat}
    (hc : StreamV2Chain rate e_start v_start e_end v_end claims) :
    e_start ≤ e_end ∧
    Cmyk.Conservation.sumNat claims ≤ (e_end - e_start) * rate ∧
    Cmyk.Conservation.sumNat claims + v_end = v_start := by
  induction hc with
  | nil e v =>
    exact ⟨Nat.le_refl e, by simp [Cmyk.Conservation.sumNat], by simp [Cmyk.Conservation.sumNat]⟩
  | @cons e0 v0 e1 v1 e_end v_end claim rest_claims h_ge h_cap h_cons _ ih =>
    have ⟨h_le_end, h_sum_cap, h_bal⟩ := ih
    have h_split : (e1 - e0) * rate + (e_end - e1) * rate = (e_end - e0) * rate := by
      rw [← Nat.add_mul]
      have h_sub : (e1 - e0) + (e_end - e1) = e_end - e0 := by omega
      rw [h_sub]
    refine ⟨Nat.le_trans h_ge h_le_end, ?_, ?_⟩
    · simp only [Cmyk.Conservation.sumNat]
      omega
    · simp only [Cmyk.Conservation.sumNat]
      omega

end Cmyk.Covenants
