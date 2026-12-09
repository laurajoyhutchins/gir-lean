import GIR.Complexity.Machine.ProducerIndexedRecord
import GIR.Complexity.Machine.ProducerFrameMachine
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Physical row-major coordinate extraction. The input is the framed
list of complete address records in variable-ID order. A single copied
unary axis selects one coordinate in every row; no selected column is
supplied to the machine. -/
namespace GIR.Complexity.ProducerCoordinateColumn
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open SubexpNormalizeProgram (filterState reverseRecordsCmd reverseRecords_eval reverseRecords_budget)
open ProducerControl (radixWord)

abbrev RowData := State 5 7
abbrev RowCode := Cmd 5 7

def rowPorts : ProducerControl.Ports 5 7 := ⟨0,1,2,3,4,5,6⟩

def rowTransfer : RowCode := .call (StackRoutines.transferProgram 0 2 0 1)
def rowCopy : RowCode := ProducerControl.copyWord rowPorts 1 4 5
def selectStacks : Fin 3 → Fin 7 := ![2,3,4]
theorem selectStacks_inj : Function.Injective selectStacks := by decide

def rowSelect : RowCode := liftCommand ProducerIndexedRecord.command 0 1 id selectStacks

def rowClear : RowCode := .call (StackRoutines.clearProgram 2 0 1)

def writerRegs : Fin 3 → Fin 5 := Fin.castAdd 2
def writerStacks : Fin 4 → Fin 7 := ![0,1,6,3]
theorem writerRegs_inj : Function.Injective writerRegs := Fin.castAdd_injective 3 2
theorem writerStacks_inj : Function.Injective writerStacks := by decide

def rowWrite : RowCode := liftCommand ProducerFrameMachine.recordCons 3 2 writerRegs writerStacks

def rowCommand : RowCode :=
  .seq rowTransfer (.seq rowCopy (.seq rowSelect (.seq rowClear rowWrite)))

structure RowReady (payload : List Bool) (axis : Nat) (acc : List Bool) (d : RowData) : Prop where
  input : d.stacks 0 = payload.reverse
  index : d.stacks 1 = radixWord axis
  row : d.stacks 2 = []
  selected : d.stacks 3 = []
  counter : d.stacks 4 = []
  scratch : d.stacks 5 = []
  output : d.stacks 6 = acc

/-- Exact measured selection and emission of one address coordinate. -/
set_option maxHeartbeats 2000000 in
theorem rowCommand_eval (pre : List (List Bool)) (selected : List Bool)
    (rest : List (List Bool)) (acc : List Bool) (d : RowData)
    (h : RowReady (encodeRecords (pre++selected::rest)) pre.length acc d) :
    ∃ t next, t ≤ 40*((encodeRecords (pre++selected::rest)).length+pre.length+1)+40 ∧
      Eval rowCommand t d next ∧
      next.stacks 0 = [] ∧ next.stacks 1 = radixWord pre.length ∧
      next.stacks 2 = [] ∧ next.stacks 3 = [] ∧ next.stacks 4 = [] ∧ next.stacks 5 = [] ∧
      next.stacks 6 = true::(Encoding.frame selected++acc) := by
  let a : RowData := ⟨readRegs d.regs 0 1 none,StackRoutines.transferStacks 0 2 d.stacks⟩
  have he : Eval rowTransfer (3*(d.stacks 0).length+3) d a :=
    .call _ (ListRegisterProgram.transfer_run 0 2 0 1 (by decide) (by decide) d.regs d.stacks)
  have a0 : a.stacks 0 = [] := StackRoutines.transferStacks_src 0 2 d.stacks (by decide)
  have a1 : a.stacks 1 = radixWord pre.length :=
    (StackRoutines.transferStacks_frame 0 2 1 d.stacks (by decide) (by decide)).trans h.index
  have a2 : a.stacks 2 = encodeRecords (pre++selected::rest) := by
    change (StackRoutines.transferStacks 0 2 d.stacks) 2 = _
    rw [StackRoutines.transferStacks_dst,h.input,h.row,List.reverse_reverse,List.append_nil]
  have a3 : a.stacks 3 = [] :=
    (StackRoutines.transferStacks_frame 0 2 3 d.stacks (by decide) (by decide)).trans h.selected
  have a4 : a.stacks 4 = [] :=
    (StackRoutines.transferStacks_frame 0 2 4 d.stacks (by decide) (by decide)).trans h.counter
  have a5 : a.stacks 5 = [] :=
    (StackRoutines.transferStacks_frame 0 2 5 d.stacks (by decide) (by decide)).trans h.scratch
  have a6 : a.stacks 6 = acc :=
    (StackRoutines.transferStacks_frame 0 2 6 d.stacks (by decide) (by decide)).trans h.output
  let b := ProducerControl.copyWordResult rowPorts 1 4 a
  have hc := ProducerControl.copyWord_eval rowPorts 1 4 5 (by decide) (by decide)
    (by decide) (by decide) a a5
  have b4 : b.stacks 4 = radixWord pre.length := by
    change (StackRoutines.copyStacks 1 4 a.stacks) 4 = _
    rw [StackRoutines.copyStacks_dst,a1,a4,List.append_nil]
  have b2 : b.stacks 2 = encodeRecords (pre++selected::rest) :=
    (ProducerControl.copyWord_stack_frame rowPorts 1 4 2 a (by decide)).trans a2
  have b3 : b.stacks 3 = [] :=
    (ProducerControl.copyWord_stack_frame rowPorts 1 4 3 a (by decide)).trans a3
  let bv := projectState id selectStacks b
  obtain ⟨cv,hsel,c0,c1,c2⟩ := ProducerIndexedRecord.command_eval pre selected rest [] bv
    (by simpa using b2) b3 b4
  let c := embedState id selectStacks b cv
  have hs := eval_liftCommand_from_state ProducerIndexedRecord.command 0 1 id selectStacks b
    Function.injective_id selectStacks_inj hsel
  have cf (i : Fin 7) (hi : ∀ j, selectStacks j ≠ i) : c.stacks i = b.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  have c0' : c.stacks 0 = [] :=
    (cf 0 (by decide)).trans ((ProducerControl.copyWord_stack_frame rowPorts 1 4 0 a (by decide)).trans a0)
  have c1' : c.stacks 1 = radixWord pre.length :=
    (cf 1 (by decide)).trans ((ProducerControl.copyWord_stack_frame rowPorts 1 4 1 a (by decide)).trans a1)
  have c2' : c.stacks 2 = encodeRecords rest := by
    have h := embedState_stack id selectStacks b cv selectStacks_inj 0
    exact h.trans (by simpa using c0)
  have c3' : c.stacks 3 = selected.reverse :=
    (embedState_stack id selectStacks b cv selectStacks_inj 1).trans c1
  have c4' : c.stacks 4 = [] :=
    (embedState_stack id selectStacks b cv selectStacks_inj 2).trans c2
  have c5' : c.stacks 5 = [] :=
    (cf 5 (by decide)).trans ((ProducerControl.copyWord_stack_frame rowPorts 1 4 5 a (by decide)).trans a5)
  have c6' : c.stacks 6 = acc :=
    (cf 6 (by decide)).trans ((ProducerControl.copyWord_stack_frame rowPorts 1 4 6 a (by decide)).trans a6)
  let e : RowData := ⟨readRegs c.regs 0 1 none,StackRoutines.clearStacks 2 c.stacks⟩
  have hclear : Eval rowClear (2*(c.stacks 2).length+3) c e :=
    .call _ (ListRegisterProgram.clear_run 2 0 1 c.regs c.stacks)
  have ef (i : Fin 7) (hi : i ≠ 2) : e.stacks i = c.stacks i :=
    StackRoutines.clearStacks_frame 2 i c.stacks hi
  have e0 := (ef 0 (by decide)).trans c0'
  have e1 := (ef 1 (by decide)).trans c1'
  have e3 := (ef 3 (by decide)).trans c3'
  have e6 := (ef 6 (by decide)).trans c6'
  let v := e.regs (writerRegs 0)
  let p := e.regs (writerRegs 1)
  let flag := e.regs (writerRegs 2)
  have hproj : projectState writerRegs writerStacks e =
      filterState v p flag [] (radixWord pre.length) acc selected.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> first | exact e0 | exact e1 | exact e6 | exact e3
  have hw := ProducerFrameMachine.recordCons_eval selected [] (radixWord pre.length) acc v p flag
  rw [← hproj] at hw
  let out := filterState true false flag [] (radixWord pre.length)
    (true::(Encoding.frame selected++acc)) []
  let next := embedState writerRegs writerStacks e out
  have hwrite := eval_liftCommand_from_state ProducerFrameMachine.recordCons 3 2
    writerRegs writerStacks e writerRegs_inj writerStacks_inj hw
  have nf (i : Fin 7) (hi : ∀ j, writerStacks j ≠ i) : next.stacks i = e.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  have htrace := he.seq (hc.seq (hs.seq (hclear.seq hwrite)))
  refine ⟨_,next,?_,htrace,?_,?_,?_,?_,?_,?_,?_⟩
  · have hpre : (encodeRecords (pre++selected::rest)).length =
        2*(pre.map List.length).sum+2*pre.length+2*selected.length+2+(encodeRecords rest).length := by
      simp only [encodeRecords_length,List.map_append,List.sum_append,List.length_append,
        List.map_cons,List.sum_cons,List.length_cons]
      omega
    have hskip' (xs : List (List Bool)) : ProducerIndexedRecord.skipCost xs =
        8*(xs.map List.length).sum+10*xs.length+1 := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [ProducerIndexedRecord.skipCost,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
        omega
    have hskip := hskip' pre
    simp only [h.input,List.length_reverse,a1,c2',hskip,
      ProducerFramingBudget.recordWriteSteps]
    have hl : (radixWord pre.length).length = pre.length+1 := by simp [radixWord]
    rw [hl]
    -- use the exact skip cost, not a separate abstract allowance
    change _ ≤ _
    omega
  · exact embedState_stack writerRegs writerStacks e out writerStacks_inj 0
  · exact embedState_stack writerRegs writerStacks e out writerStacks_inj 1
  · exact (nf 2 (by decide)).trans (StackRoutines.clearStacks_src 2 c.stacks)
  · exact embedState_stack writerRegs writerStacks e out writerStacks_inj 3
  · exact (nf 4 (by decide)).trans ((ef 4 (by decide)).trans c4')
  · exact (nf 5 (by decide)).trans ((ef 5 (by decide)).trans c5')
  · exact embedState_stack writerRegs writerStacks e out writerStacks_inj 2

#print axioms rowCommand_eval
end GIR.Complexity.ProducerCoordinateColumn
