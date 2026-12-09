import GIR.Complexity.Machine.AdviceTableFinalizationBridge
import GIR.Complexity.Machine.AdviceScalarFinalization

/-! Concrete traversal-to-signed-coefficient composition. The canonical
arithmetic contract is discharged by the existing executable finalizer. -/
namespace GIR.Complexity.AdviceTableFinalization
open GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open AdviceConstant (mass)
open AdviceTableTraversal (Data Code payload records clean outer finalizerCost)

def command : Code := .seq AdviceTableTraversal.command
  (AdviceTableTraversal.finalize AdviceScalarFinalization.command)

theorem arithmetic_contract :
    AdviceTableTraversal.FinalizerContract AdviceScalarFinalization.command := by
  exact AdviceScalarFinalization.command_eval

/-- The actual serialized advice list is consumed and its signed constant
is returned canonically on stack 2 and register 10, with the archive and
unread suffix preserved. All local arithmetic and parsing are charged. -/
theorem command_eval
    (s : Mask) (d B : Nat) (vs : List Int) (r : Fin 21 → Bool) (suffix : List Bool)
    (hl : (hintKeys s.length d).length = vs.length)
    (hmass : mass ((hintKeys s.length d).zip vs) ≤ 2^B) (v p f : Bool) :
    let entries := (hintKeys s.length d).zip vs
    let z := GIR.Linear.constant s d (lookup (hintKeys s.length d) vs)
    ∃ t b, Eval command t
        (RecordPrograms.state outer (clean r ⟨0,0⟩ s [] []) v p f
          (encodeRecords (records (hintKeys s.length d) vs) ++ suffix) []) b ∧
      t ≤ 3+entries.length*(42*s.length+60*B+289)+finalizerCost B ∧
      b.stacks 2 = binaryNat z.natAbs ∧ b.regs 10 = decide (z < 0) ∧
      b.stacks 6 = s ∧ b.stacks 7 = suffix :=
  AdviceTableTraversal.traverse_finalize_eval AdviceScalarFinalization.command
    arithmetic_contract s d B vs r suffix hl hmass v p f

#print axioms arithmetic_contract
#print axioms command_eval
end GIR.Complexity.AdviceTableFinalization
