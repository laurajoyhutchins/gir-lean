import GIR.Complexity.Composition.ContractMachine
import ToTuring.Machine.Host

namespace GIRTests.ContractNumbering
open Groundwork Groundwork.TM Groundwork.TM.ContractMachine Turing GIR.Contract.V1

private def unitLabels : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv := by intro x; cases x; rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def identityProgram : Program :=
  numberedConstructive Groundwork.Host.skip unitLabels

-- These evaluate a genuinely concrete Program rather than a choice-based term.
#guard identityProgram.stackMax == 9
#guard identityProgram.stateMax == 14
#guard identityProgram.labelMax == 0
#guard identityProgram.inputStack.val == 0

private def replay : IO Unit := do
  let P := identityProgram
  let input := [true, false, true]
  let some c := TM2.step P.m (initList P.toFinTM2 input)
    | throw (IO.userError "identity program did not step")
  unless c.l.isNone && c.stk P.outputStack == input && c.var == P.initialState do
    throw (IO.userError "constructive numbering replay mismatch")

#eval replay

end GIRTests.ContractNumbering
