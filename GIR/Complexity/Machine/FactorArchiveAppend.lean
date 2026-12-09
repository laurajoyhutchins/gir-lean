import GIR.Complexity.Machine.ProducerFrameMachine
import GIR.Complexity.Machine.ProducerBatchLink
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


/-- Initialize the destination terminator physically and restore a reverse
factor archive to source visitation order. This is the same finite command
as the batch-stream finalizer, but its theorem is over arbitrary factor
record words rather than Batch. -/
theorem restore_initialized_eval (fs : List (List Bool)) (work : List Bool)
    (v p flag : Bool) :
    ∃ steps ≤ 10*(encodeRecords fs).length+2,
      Eval ProducerBatchLink.finishLocal steps
        (filterState v p flag (encodeRecords fs.reverse) work [] [])
        (filterState false true false [] work (encodeRecords fs) []) := by
  let src := encodeRecords fs.reverse
  let d := filterState v p flag src work [] []
  have hset : Eval (.base (.atom (.set (0 : Fin 3) false))) 1 d
      (filterState false p flag src work [] []) := by
    apply Eval.base
    simpa [d,filterState,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,SubexpPostfixControl.triple] using
      StructuredProgram.Eval.atom (.set (0 : Fin 3) false) d
  let a := filterState false p flag src work [] []
  have hpush : Eval (.base (.atom (.push (2 : Fin 4) (0 : Fin 3)))) 1 a
      (filterState false p flag src work (encodeRecords []) []) := by
    apply Eval.base
    simpa [a,filterState,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,SubexpPostfixControl.quadruple,
      encodeRecords,Encoding.encodeList] using
      StructuredProgram.Eval.atom (.push (2 : Fin 4) (0 : Fin 3)) a
  obtain ⟨u,hu,hr⟩ := restore_eval fs [] work false p flag
  rw [List.append_nil] at hr
  exact ⟨1+(1+u),by omega,hset.seq (hpush.seq hr)⟩

#print axioms restore_initialized_eval

#print axioms reverseWord_eval
#print axioms command_eval
#print axioms command_allowance
#print axioms restore_eval
end GIR.Complexity.FactorArchiveAppend
