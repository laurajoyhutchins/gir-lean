import GIR.Complexity.Composition.NumberedMachine
import GIR.Complexity.Composition.ConstructiveHost

namespace GIRTests.NumberedWitness
open Groundwork Groundwork.TM PolyTWitness

private def reverseW : PolyTWitness (fun w : List Bool => w.reverse) :=
  reverse id'

private def directedW : PolyTWitness
    (fun p : Nat × List Nat => p.2.map (fun q => q+p.1)) := by numbered_fun

#eval directedW.fragment.code.count

-- Exercise the actual constant behind the exported decide alias, its
-- unfolded recursor, and a Boolean conditional on a decidable predicate.
private def decisionW : PolyTWitness
    (fun p : Nat × Nat => decide (p.1 = p.2)) := by
  numbered_fun

private def unfoldedDecisionW : PolyTWitness
    (fun p : Nat × Nat => decide (p.1 = p.2)) := by
  unfold Decidable.decide
  numbered_fun

private def conditionalW : PolyTWitness
    (fun p : Nat × Nat => if p.1 < p.2 then p.1 else p.2) := by
  numbered_fun

example : PolyT (fun p : Nat × Nat => decide (p.1 = p.2)) :=
  decisionW.toPolyT

example : PolyT (fun p : Nat × Nat => decide (p.1 = p.2)) :=
  unfoldedDecisionW.toPolyT

example : PolyT (fun p : Nat × Nat => if p.1 < p.2 then p.1 else p.2) :=
  conditionalW.toPolyT

#eval decisionW.fragment.code.count
#eval unfoldedDecisionW.fragment.code.count
#eval conditionalW.fragment.code.count

private def additionW : PolyTWitness (fun p : Nat × Nat => p.1+p.2) :=
  add (fst id') (snd id')

-- Force executable label codes through fold, list and binary arithmetic.
#eval reverseW.fragment.code.count
#eval additionW.fragment.code.count

example : PolyT (fun p : Nat × Nat => p.1+p.2) := additionW.toPolyT
open GIR.Complexity.ContractInput GIR.Complexity.ContractAnswer GIR.Complexity.RawCounter

example : PolyT parse := parse_numbered.toPolyT
example : PolyT narrow := narrow_numbered.toPolyT
example : PolyT answer := answer_numbered.toPolyT
#eval answer_numbered.fragment.code.count

example : PolyT GIR.Complexity.PolyTOccurrenceRun.preparationInput :=
  GIR.Complexity.PolyTOccurrenceRun.preparationInput_numbered.toPolyT

example : PolyT GIR.Complexity.PolyTPreparationRun.parameters :=
  GIR.Complexity.PolyTPreparationRun.parameters_numbered.toPolyT

-- Do not force the complete transition table during elaboration.
example : GIR.Contract.V1.Accepts GIR.Complexity.ConstructiveHost.executableMachine :=
  GIR.Complexity.ConstructiveHost.executableMachine_accepts

-- Check the actual assignment witness's connection to the prepared-counter
-- storage certificate, without evaluating its potentially large coefficient.
open GIR.Complexity.ConstructiveHost in
example (E : Nat) : concretePreparedStorageBound E ≤
    concretePreparedStorageWitness.scale * (E+1)^concretePreparedStorageWitness.degree :=
  concretePreparedStorageWitness.le_separate E

end GIRTests.NumberedWitness
