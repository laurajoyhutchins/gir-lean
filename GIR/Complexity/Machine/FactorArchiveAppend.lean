import GIR.Complexity.Machine.ProducerFrameMachine
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! Physically append a canonical polynomial word to the reverse factor
archive used by the measured factor fold. No intermediate encoder call
is performed. The word is consumed and the caller's work port is framed. -/
namespace GIR.Complexity.FactorArchiveAppend
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open SubexpNormalizeProgram (filterState reverseRecordsCmd reverseRecords_eval reverseRecords_budget)
open ProducerFrameMachine (Data Code)
open ProducerFramingBudget

def reverseWord : Code := .call (StackRoutines.transferProgram 0 3 0 1)
def command : Code := .seq reverseWord ProducerFrameMachine.recordCons

theorem reverseWord_eval (bits work archive : List Bool) (v p flag : Bool) :
    Eval reverseWord (3*bits.length+3)
      (filterState v p flag bits work archive [])
      (filterState false false flag [] work archive bits.reverse) := by
  let d := filterState v p flag bits work archive []
  have h := ListRegisterProgram.transfer_run (r:=3) (s:=4) 0 3 0 1
    (by decide) (by decide) d.regs d.stacks
  have he : (⟨readRegs d.regs 0 1 none,StackRoutines.transferStacks 0 3 d.stacks⟩ : Data) =
      filterState false false flag [] work archive bits.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> simp [d,filterState,readRegs,SubexpPostfixControl.triple]
    · funext i; fin_cases i <;> simp [d,filterState,StackRoutines.transferStacks,SubexpPostfixControl.quadruple]
  change Eval reverseWord (3*bits.length+3) d _
  rw [← he]
  exact .call _ h

theorem command_eval (bits work : List Bool) (acc : List (List Bool)) (v p flag : Bool) :
    Eval command (3*bits.length+3+recordWriteSteps bits)
      (filterState v p flag bits work (encodeRecords acc) [])
      (filterState true false flag [] work (encodeRecords (bits::acc)) []) :=
  (reverseWord_eval bits work (encodeRecords acc) v p flag).seq
    (ProducerFrameMachine.recordCons_eval bits [] work (encodeRecords acc) false false flag)

theorem command_allowance (bits : List Bool) :
    3*bits.length+3+recordWriteSteps bits = 8*bits.length+10 := by
  unfold recordWriteSteps
  omega

/-- Restore source visitation order for factor archives, not just
contraction batches. The output terminator must be physically present. -/
theorem restore_eval (fs : List (List Bool)) (suffix work : List Bool) (v p flag : Bool) :
    ∃ steps ≤ 10*(encodeRecords fs).length,
      Eval reverseRecordsCmd steps
        (filterState v p flag (encodeRecords fs.reverse ++ suffix)
          work (encodeRecords []) [])
        (filterState false true false suffix work (encodeRecords fs) []) := by
  obtain ⟨n, hn, he⟩ := reverseRecords_eval fs.reverse [] suffix work v p flag
  refine ⟨n, ?_, ?_⟩
  · rw [reverseRecords_budget] at hn
    have hl := encodeRecords_length fs
    simp only [List.map_reverse,List.sum_reverse,List.length_reverse] at hn
    omega
  · simpa using he

#print axioms reverseWord_eval
#print axioms command_eval
#print axioms command_allowance
#print axioms restore_eval
end GIR.Complexity.FactorArchiveAppend
