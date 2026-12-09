import GIR.Complexity.Machine.AdviceScalarRecordBridge
import GIR.Complexity.Machine.AdviceTableFinalization

/-! Concrete fixed machine from a serialized advice table and unary
exponent width to the sparse constant-term record. -/
namespace GIR.Complexity.AdviceScalarRecord
open GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open AdviceConstant (mass)
open AdviceTableTraversal (finalizerCost)
open AdviceScalarRecordBridge (Data Code adviceView allowance)

def command : Code := AdviceScalarRecordBridge.command AdviceScalarFinalization.command

theorem command_eval
    (s : Mask) (d B W : Nat) (vs : List Int) (r : Fin 21 → Bool) (suffix : List Bool)
    (hl : (hintKeys s.length d).length = vs.length)
    (hmass : mass ((hintKeys s.length d).zip vs) ≤ 2^B) (v p f : Bool)
    (a : Data) (acc : List (List Bool))
    (hstart : adviceView a = RecordPrograms.state AdviceTableTraversal.outer
      (AdviceTableTraversal.clean r ⟨0,0⟩ s [] []) v p f
      (encodeRecords (AdviceTableTraversal.records (hintKeys s.length d) vs) ++ suffix) [])
    (h13 : a.stacks 13 = List.replicate W true) (h14 : a.stacks 14 = [])
    (h15 : a.stacks 15 = []) (h16 : a.stacks 16 = []) (h17 : a.stacks 17 = encodeRecords acc) :
    let entries := (hintKeys s.length d).zip vs
    let z := GIR.Linear.constant s d (lookup (hintKeys s.length d) vs)
    ∃ n b, Eval command n a b ∧
      n ≤ 3+entries.length*(42*s.length+60*B+289)+finalizerCost B+1+allowance W z ∧
      b.stacks 17 = encodeRecords (SparseScalarRecord.append W z acc) ∧
      b.stacks 2 = [] ∧ b.stacks 13 = [] ∧ b.stacks 14 = [] ∧ b.stacks 15 = [] ∧ b.stacks 16 = [] ∧
      b.stacks 6 = s ∧ b.stacks 7 = suffix :=
  AdviceScalarRecordBridge.command_eval AdviceScalarFinalization.command
    AdviceTableFinalization.arithmetic_contract s d B W vs r suffix hl hmass v p f
    a acc hstart h13 h14 h15 h16 h17

#print axioms command_eval
end GIR.Complexity.AdviceScalarRecord
