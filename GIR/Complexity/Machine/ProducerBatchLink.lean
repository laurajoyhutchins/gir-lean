import GIR.Complexity.Machine.ProducerBatchAppend
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Direct physical alias between the fixed 71-register/53-stack outer
product machine's output and the measured batch writer. No copying or
host serialization occurs between calls. The unary axis archive and
reverse stream accumulator occupy disjoint physical stacks. -/
namespace GIR.Complexity.ProducerBatchLink
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open SubexpNormalizeProgram (filterState reverseRecordsCmd)
open ContractionBatch (Batch)

abbrev Data := State 74 57
abbrev Code := Cmd 74 57

def productRegs : Fin 71 → Fin 74 := Fin.castAdd 3
def productStacks : Fin 53 → Fin 57 := Fin.castAdd 4
def batchRegs : Fin 3 → Fin 74 := ![71,72,73]
def batchStacks : Fin 4 → Fin 57 := ![53,54,0,55]
def finalStacks : Fin 4 → Fin 57 := ![53,54,56,55]

theorem productRegs_inj : Function.Injective productRegs := Fin.castAdd_injective 71 3
theorem productStacks_inj : Function.Injective productStacks := Fin.castAdd_injective 53 4
theorem batchRegs_inj : Function.Injective batchRegs := by decide
theorem batchStacks_inj : Function.Injective batchStacks := by decide
theorem finalStacks_inj : Function.Injective finalStacks := by decide

def productView (d : Data) := projectState productRegs productStacks d

def appendProduced (producer : Cmd 71 53) : Code :=
  .seq (liftCommand producer 52 0 productRegs productStacks)
    (liftCommand ProducerBatchAppend.command 2 0 batchRegs batchStacks)

def appendSteps (b : Batch) : Nat :=
  5*b.axisWord.length+8+(3*b.payload.length+3+(5*b.payload.length+7))

/-- A single measured execution with an actual producer trace premise.
The existing controller must compute the axis archive; this theorem
does not assume that a Lean polynomial can be injected into a stack. -/
theorem appendProduced_eval (producer : Cmd 71 53) (d : Data)
    (b : Batch) (acc : List (List Bool)) (work : List Bool)
    (t : Nat) (out : State 71 53)
    (hp : Eval producer t (productView d) out)
    (hout : out.stacks 0 = encodeRecords (b.terms.map TermWords.payload))
    (hacc : d.stacks 53 = encodeRecords acc) (hwork : d.stacks 54 = work)
    (haxis : d.stacks 55 = b.axisWord.reverse) :
    ∃ e, Eval (appendProduced producer) (t+1+(appendSteps b+1)) d e ∧
      e.stacks 53 = encodeRecords (b.payload::acc) ∧ e.stacks 54 = work ∧
      e.stacks 0 = [] ∧ e.stacks 55 = [] ∧ e.stacks 56 = d.stacks 56 ∧
      (∀ i : Fin 53, i ≠ 0 → e.stacks (productStacks i) = out.stacks i) ∧
      (∀ i : Fin 71, e.regs (productRegs i) = out.regs i) := by
  let a := embedState productRegs productStacks d out
  have ha := eval_liftCommand_from_state producer 52 0 productRegs productStacks d
    productRegs_inj productStacks_inj hp
  have hf (i : Fin 57) (hi : 53 ≤ i.val) : a.stacks i = d.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have h : (productStacks j).val < 53 := j.isLt
    rw [hj] at h
    omega
  have h0 : a.stacks 0 = encodeRecords (b.terms.map TermWords.payload) :=
    (embedState_stack productRegs productStacks d out productStacks_inj 0).trans hout
  let v := a.regs 71
  let p := a.regs 72
  let flag := a.regs 73
  have hs : projectState batchRegs batchStacks a =
      filterState v p flag (encodeRecords acc) work
        (encodeRecords (b.terms.map TermWords.payload)) b.axisWord.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i
      · exact (hf 53 (by decide)).trans hacc
      · exact (hf 54 (by decide)).trans hwork
      · exact h0
      · exact (hf 55 (by decide)).trans haxis
  let z := filterState true false flag (encodeRecords (b.payload::acc)) work [] []
  have hz := ProducerBatchAppend.command_eval b acc work v p flag
  rw [← hs] at hz
  let e := embedState batchRegs batchStacks a z
  have he := eval_liftCommand_from_state ProducerBatchAppend.command 2 0
    batchRegs batchStacks a batchRegs_inj batchStacks_inj hz
  refine ⟨e,ha.seq he,?_,?_,?_,?_,?_,?_,?_⟩
  · exact embedState_stack batchRegs batchStacks a z batchStacks_inj 0
  · exact embedState_stack batchRegs batchStacks a z batchStacks_inj 1
  · exact embedState_stack batchRegs batchStacks a z batchStacks_inj 2
  · exact embedState_stack batchRegs batchStacks a z batchStacks_inj 3
  · exact (embedState_stack_frame batchRegs batchStacks a z 56 (by decide)).trans
      (hf 56 (by decide))
  · intro i hi
    have hn : ¬ ∃ j, batchStacks j = productStacks i := by
      rintro ⟨j,hj⟩
      have hil : (productStacks i).val < 53 := i.isLt
      fin_cases j
      · change (53 : Fin 57) = productStacks i at hj
        rw [← hj] at hil; omega
      · change (54 : Fin 57) = productStacks i at hj
        rw [← hj] at hil; omega
      · apply hi
        apply productStacks_inj
        exact hj.symm
      · change (55 : Fin 57) = productStacks i at hj
        rw [← hj] at hil; omega
    exact (embedState_stack_frame batchRegs batchStacks a z _ hn).trans
      (embedState_stack productRegs productStacks d out productStacks_inj i)
  · intro i
    have hn : ¬ ∃ j, batchRegs j = productRegs i := by
      rintro ⟨j,hj⟩
      have hil : (productRegs i).val < 71 := i.isLt
      have hjl : 71 ≤ (batchRegs j).val := by fin_cases j <;> decide
      rw [hj] at hjl; omega
    exact (embedState_register_frame batchRegs batchStacks a z _ hn).trans
      (embedState_register productRegs productStacks d out productRegs_inj i)

/-- Allocate the final output word on an independent port. The list
terminator is written by two actual Boolean instructions. -/
def finishLocal : Cmd 3 4 :=
  .seq (.base (.atom (.set 0 false)))
    (.seq (.base (.atom (.push 2 0))) reverseRecordsCmd)

def finish : Code := liftCommand finishLocal 0 2 batchRegs finalStacks

theorem finishLocal_eval (bs : List Batch) (work : List Bool) (v p flag : Bool) :
    ∃ t, t ≤ 10*(encodeRecords (bs.map Batch.payload)).length+2 ∧
      Eval finishLocal t
        (filterState v p flag (encodeRecords ((bs.map Batch.payload).reverse)) work [] [])
        (filterState false true false [] work (encodeRecords (bs.map Batch.payload)) []) := by
  let src := encodeRecords ((bs.map Batch.payload).reverse)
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
      StructuredProgram.State.ofCfg,execInstr,SubexpPostfixControl.quadruple,encodeRecords,Encoding.encodeList] using
      StructuredProgram.Eval.atom (.push (2 : Fin 4) (0 : Fin 3)) a
  obtain ⟨u,hu,hr⟩ := ProducerFrameMachine.restoreBatchOrder_eval bs [] work false p flag
  rw [List.append_nil] at hr
  exact ⟨1+(1+u),by omega,hset.seq (hpush.seq hr)⟩

theorem finish_eval (d : Data) (bs : List Batch) (work : List Bool)
    (hsrc : d.stacks 53 = encodeRecords ((bs.map Batch.payload).reverse))
    (hw : d.stacks 54 = work) (haxis : d.stacks 55 = []) (hout : d.stacks 56 = []) :
    ∃ t e, t ≤ 10*(encodeRecords (bs.map Batch.payload)).length+3 ∧
      Eval finish t d e ∧ e.stacks 56 = encodeRecords (bs.map Batch.payload) ∧
      e.stacks 53 = [] ∧ e.stacks 54 = work ∧ e.stacks 55 = [] := by
  let v := d.regs 71
  let p := d.regs 72
  let flag := d.regs 73
  have hs : projectState batchRegs finalStacks d =
      filterState v p flag (encodeRecords ((bs.map Batch.payload).reverse)) work [] [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i
      · exact hsrc
      · exact hw
      · exact hout
      · exact haxis
  obtain ⟨u,hu,he⟩ := finishLocal_eval bs work v p flag
  rw [← hs] at he
  let z := filterState false true false [] work (encodeRecords (bs.map Batch.payload)) []
  let e := embedState batchRegs finalStacks d z
  refine ⟨u+1,e,by omega,eval_liftCommand_from_state finishLocal 0 2
    batchRegs finalStacks d batchRegs_inj finalStacks_inj he,?_,?_,?_,?_⟩
  · exact embedState_stack batchRegs finalStacks d z finalStacks_inj 2
  · exact embedState_stack batchRegs finalStacks d z finalStacks_inj 0
  · exact embedState_stack batchRegs finalStacks d z finalStacks_inj 1
  · exact embedState_stack batchRegs finalStacks d z finalStacks_inj 3

/-- A fixed controller command and final restoration execute as one
command. Its measured reverse-stream output is a premise to discharge
using the concrete nested enumeration contracts. -/
def complete (enumerate : Code) : Code := .seq enumerate finish

theorem complete_eval (enumerate : Code) (d middle : Data) (bs : List Batch)
    (work : List Bool) (u : Nat) (h : Eval enumerate u d middle)
    (hsrc : middle.stacks 53 = encodeRecords ((bs.map Batch.payload).reverse))
    (hw : middle.stacks 54 = work) (ha : middle.stacks 55 = [])
    (ho : middle.stacks 56 = []) :
    ∃ t out, t ≤ u+10*(encodeRecords (bs.map Batch.payload)).length+3 ∧
      Eval (complete enumerate) t d out ∧ out.stacks 56 = encodeRecords (bs.map Batch.payload) := by
  obtain ⟨v,out,hv,he,hout,_,_,_⟩ := finish_eval middle bs work hsrc hw ha ho
  exact ⟨u+v,out,by omega,h.seq he,hout⟩

#print axioms appendProduced_eval
#print axioms finishLocal_eval
#print axioms finish_eval
#print axioms complete_eval
end GIR.Complexity.ProducerBatchLink
