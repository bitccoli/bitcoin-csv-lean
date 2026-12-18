import Cmyk.Vm
import Cmyk.VmExec

/-!
  Cmyk.VmVectors — Kernel-checked shared VM execution vectors matching
  `crates/cmyk-vm/tests/vm_vectors.rs` and `crates/cmyk-zk/tests/p3_circuits.rs`.
-/

namespace Cmyk.VmVectors

open Cmyk.Vm
open Cmyk.VmExec

private def h2Toy (a b : Nat) : Nat := a + b + 1
private def h3Toy (a b c : Nat) : Nat := a + b + c + 1

private def zeroCtx : TxCtx :=
  { epoch := 0
  , self := zeroCoin
  , p0 := 0, p1 := 0, p2 := 0, p3 := 0, p4 := 0, p5 := 0
  , out0 := zeroCoin
  , out1 := zeroCoin
  }

private def zeroWit : Wit := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private def lastRegsTuple (rows : Array TraceRow) : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  if h : rows.size > 0 then
    let r := (rows[rows.size - 1]' (Nat.sub_lt h Nat.zero_lt_one)).regs
    some (r.r0, r.r1, r.r2, r.r3, r.r4, r.r5, r.r6)
  else none

private def execOkRegs (prog : List Instr) (expected : Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  match execTrace h2Toy h3Toy prog zeroCtx zeroWit with
  | .ok rows => lastRegsTuple rows == some expected
  | .error _ => false

/-- Vector 1: Program without `ASSERT` is rejected by `validateProgram`. -/
theorem vector_no_assert_rejected :
    (validateProgram [.ldi .r0 42, .add .r1 .r0 .r0]).isOk = false := by
  decide

/-- Vector 2: Arithmetic + equality + assert (`21 + 21 == 42`) using `<= 2` `LDI` lanes. -/
private def arithProg : List Instr :=
  [ .ldi .r0 21
  , .add .r1 .r0 .r0
  , .ldi .r2 42
  , .eq .r3 .r1 .r2
  , .assert .r3
  ]

theorem vector_arith_eq_passes :
    execOkRegs arithProg (21, 42, 42, 1, 0, 0, 0) = true := by
  decide

/-- Vector 2b: Exceeding 2 `LDI` lanes is rejected by `validateProgram`. -/
theorem vector_too_many_imms_rejected :
    (validateProgram [.ldi .r0 1, .ldi .r1 2, .ldi .r2 3, .assert .r0]).isOk = false := by
  decide

/-- Vector 3: `ASSERT(0)` is rejected. -/
theorem vector_assert_zero_rejected :
    (execTrace h2Toy h3Toy [.ldi .r0 0, .assert .r0] zeroCtx zeroWit).isOk = false := by
  decide

/-- Vector 4: `LE` boundary (`100 <= 100` -> `1`, `101 <= 100` -> `0`). -/
private def leProg : List Instr :=
  [ .ldi .r0 100
  , .ldi .r1 1
  , .le .r2 .r0 .r0
  , .add .r3 .r0 .r1
  , .le .r4 .r3 .r0
  , .iszero .r5 .r4
  , .mul .r6 .r2 .r5
  , .assert .r6
  ]

theorem vector_le_boundary_exact :
    execOkRegs leProg (100, 1, 1, 101, 0, 1, 1) = true := by
  decide

end Cmyk.VmVectors
