/-
  Cmyk.VmExec — Executable Lean 4 VM Runner, Static Program Validator, and Trace Exporter.
  Reuses `Cmyk.Vm.stepInstr` directly so execution and formal proofs share one definition.
-/

import Cmyk.Vm

namespace Cmyk.VmExec

open Cmyk.Vm

structure TraceRow where
  pc    : Nat
  instr : Instr
  regs  : Regs

def validateProgram (prog : List Instr) : Except String Unit := do
  if prog.length > 32 then
    throw s!"program exceeds 32 slots ({prog.length})"
  let mut hashes := 0
  let mut compares := 0
  let mut imms := 0
  let mut asserts := 0
  for ins in prog do
    match ins with
    | .h2 .. | .h3 .. => hashes := hashes + 1
    | .le .. => compares := compares + 1
    | .ldi .. => imms := imms + 1
    | .assert .. => asserts := asserts + 1
    | _ => pure ()
  if hashes > 2 then
    throw s!"program exceeds 2 hash lanes ({hashes})"
  if compares > 2 then
    throw s!"program exceeds 2 compare lanes ({compares})"
  if imms > 2 then
    throw s!"program exceeds 2 immediate lanes ({imms})"
  if asserts == 0 then
    throw "program must contain at least one ASSERT"
  pure ()

def execTrace
    (H2 : Nat → Nat → Nat)
    (H3 : Nat → Nat → Nat → Nat)
    (prog : List Instr)
    (ctx : TxCtx)
    (wit : Wit) : Except String (Array TraceRow) := do
  validateProgram prog
  let mut r : Regs := ⟨0, 0, 0, 0, 0, 0, 0⟩
  let mut rows : Array TraceRow := Array.mkEmpty prog.length
  let mut pc := 0
  for ins in prog do
    match stepInstr H2 H3 ctx wit r ins with
    | none => throw s!"VM rejected at pc={pc}"
    | some r' =>
        rows := rows.push { pc := pc, instr := ins, regs := r' }
        r := r'
        pc := pc + 1
  return rows

end Cmyk.VmExec
