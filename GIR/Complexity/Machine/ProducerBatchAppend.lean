import GIR.Complexity.Machine.ProducerFrameMachine
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases

/-! Actual batch append. The completed contraction polynomial is on
stack 2, the reversed unary axis word on stack 3, and the accumulated
reverse batch stream on stack 0. The command constructs the batch header,
reverses the completed payload by a real transfer, and prepends the
escaped record to the stream. It preserves stack 1, and clears both
input ports. The caller still owes the generation of the axis word and
the contraction polynomial. -/
namespace GIR.Complexity.ProducerBatchAppend
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open SubexpNormalizeProgram (filterState emitRecordProgram emitRecord_trace)
open ContractionBatch (Batch)
open ProducerFrameMachine (Data Code)

def swap : Fin 4 → Fin 4 := ![2,1,0,3]
theorem swap_injective : Function.Injective swap := by decide

private theorem swap_state (frame : Data) (v p flag : Bool)
    (source work output payload : List Bool) :
    embedState id swap frame (filterState v p flag source work output payload) =
      filterState v p flag output work source payload := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    exact embedState_register id swap frame _ Function.injective_id i
  · funext i
    fin_cases i
    · exact embedState_stack id swap frame _ swap_injective 2
    · exact embedState_stack id swap frame _ swap_injective 1
    · exact embedState_stack id swap frame _ swap_injective 0
    · exact embedState_stack id swap frame _ swap_injective 3

def reverseBatch : Code := .call (StackRoutines.transferProgram 2 3 0 1)

theorem reverseBatch_eval (source work payload : List Bool) (flag : Bool) :
    Eval reverseBatch (3*payload.length+3)
      (filterState true true flag source work payload [])
      (filterState false false flag source work [] payload.reverse) := by
  let d := filterState true true flag source work payload []
  have h := ListRegisterProgram.transfer_run (r := 3) (s := 4) 2 3 0 1
    (by decide) (by decide) d.regs d.stacks
  have he : (⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks 2 3 d.stacks⟩ : Data) =
      filterState false false flag source work [] payload.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [d,filterState,readRegs,SubexpPostfixControl.triple]
    · funext i
      fin_cases i <;> simp [d,filterState,StackRoutines.transferStacks,SubexpPostfixControl.quadruple]
  change Eval reverseBatch (3*payload.length+3) d _
  rw [← he]
  exact .call _ h

def prependBatch : Code := .call (ProgramLinking.liftProgram emitRecordProgram id swap)

theorem prependBatch_eval (bits work : List Bool) (acc : List (List Bool)) (flag : Bool) :
    Eval prependBatch (5*bits.length+7)
      (filterState false false flag (encodeRecords acc) work [] bits.reverse)
      (filterState true false flag (encodeRecords (bits::acc)) work [] []) := by
  let frame := filterState false false flag (encodeRecords acc) work [] bits.reverse
  have h := eval_call_lifted emitRecordProgram id swap frame Function.injective_id swap_injective
    (emitRecord_trace bits [] work (encodeRecords acc) false false flag)
  rw [swap_state,swap_state] at h
  exact h

def command : Code := .seq ProducerFrameMachine.frameOnto (.seq reverseBatch prependBatch)

/-- This command consumes the actual pre-serialized term list, rather
than constructing that list by an uncharged semantic function. -/
theorem command_eval (b : Batch) (acc : List (List Bool))
    (work : List Bool) (v p flag : Bool) :
    Eval command (5*b.axisWord.length+8+(3*b.payload.length+3+(5*b.payload.length+7)))
      (filterState v p flag (encodeRecords acc) work
        (encodeRecords (b.terms.map TermWords.payload)) b.axisWord.reverse)
      (filterState true false flag (encodeRecords (b.payload::acc)) work [] []) :=
  (ProducerFrameMachine.batchHeader_eval b (encodeRecords acc) work v p flag).seq
    ((reverseBatch_eval (encodeRecords acc) work b.payload flag).seq
      (prependBatch_eval b.payload work acc flag))

theorem command_allowance (b : Batch) :
    5*b.axisWord.length+8+(3*b.payload.length+3+(5*b.payload.length+7)) ≤
      20*(b.payload.length+1) := by
  have h : b.axisWord.length ≤ b.payload.length := by
    unfold Batch.payload
    rw [List.length_append,Encoding.length_frame]
    omega
  omega

#print axioms swap_injective
#print axioms reverseBatch_eval
#print axioms prependBatch_eval
#print axioms command_eval
#print axioms command_allowance
end GIR.Complexity.ProducerBatchAppend
