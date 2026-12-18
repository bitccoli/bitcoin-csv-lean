/-
  Cmyk.Field — Exact Pasta base field constants and fundamental bounds.
  Mirrors `cmyk-vm::field` and `plans/02b-cmyk-spec.md §1`.
-/

namespace Cmyk

/-- Pasta base field modulus `p` (`2^254 < p < 2^254 + 2^127`). -/
def PASTA_P : Nat :=
  0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001

/-- `2^64` (note value and fee range bound). -/
def TWO_64 : Nat := 2 ^ 64

/-- `2^128` (`cmyk-vm` `LE` 128-bit comparison bound). -/
def TWO_128 : Nat := 2 ^ 128

/-- `2^252` (canonical 252-bit key truncation bound). -/
def TWO_252 : Nat := 2 ^ 252

/-- `2^254` (`4 * 2^252`, maximum representable value of `low252` with 2-bit `top`). -/
def TWO_254 : Nat := 2 ^ 254

/-- Maximum epoch IMT capacity (`4^7 = 16,384` leaves, `TREE_DEPTH = 7`). -/
def EPOCH_MAX_LEAVES : Nat := 4 ^ 7

theorem pasta_p_pos : 0 < PASTA_P := by decide

theorem one_lt_pasta_p : 1 < PASTA_P := by decide

theorem two252_pos : 0 < TWO_252 := by decide

theorem two64_mul_two64_eq_two128 : TWO_64 * TWO_64 = TWO_128 := by decide

theorem two128_lt_pasta_p : TWO_128 < PASTA_P := by decide

theorem two_mul_two128_lt_pasta_p : 2 * TWO_128 < PASTA_P := by decide

theorem two252_mul_four : 4 * TWO_252 = TWO_254 := by decide

theorem two254_lt_pasta_p : TWO_254 < PASTA_P := by decide

theorem two252_lt_pasta_p : TWO_252 < PASTA_P := by decide

theorem two_mul_two252_lt_pasta_p : 2 * TWO_252 < PASTA_P := by decide

theorem four_u64_lt_pasta_p : 4 * TWO_64 < PASTA_P := by decide

theorem five_u64_lt_pasta_p : 5 * TWO_64 < PASTA_P := by decide

/-- Field element in `F_p`, represented canonically as `Fin PASTA_P`. -/
abbrev Fp := Fin PASTA_P

end Cmyk
