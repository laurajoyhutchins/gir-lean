import GIR.Complexity.Machine.ProducerIndexedRecord
import GIR.Complexity.Machine.ProducerArchiveCopy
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


abbrev Data := State 8 8
abbrev Code := Cmd 8 8

def ports : RecordPrograms.Ports 8 8 where
  tag := 5
  present := 6
  found := 7
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def rowRegs : Fin 5 → Fin 8 := Fin.castAdd 3
def rowStacks : Fin 7 → Fin 8 := Fin.succ
theorem rowRegs_inj : Function.Injective rowRegs := Fin.castAdd_injective 5 3
theorem rowStacks_inj : Function.Injective rowStacks := Fin.succ_injective 7

def callback : Code := liftCommand rowCommand 0 6 rowRegs rowStacks

def Invariant (axis : Nat) (d : Data) : Prop :=
  d.stacks 2 = radixWord axis ∧ d.stacks 3 = [] ∧ d.stacks 4 = [] ∧
  d.stacks 5 = [] ∧ d.stacks 6 = []

/-- Pure specification of the selected coordinate, used only in the
callback proof. The executable command uses the index stack. -/
def pick (axis : Nat) (bits : List Bool) : List Bool :=
  ((readRecords bits).map (fun p => (p.1.drop axis).headD [])).getD []

theorem pick_encoded (pre : List (List Bool)) (selected : List Bool)
    (rest : List (List Bool)) :
    pick pre.length (encodeRecords (pre++selected::rest)) = selected := by
  simp [pick]

def ValidRow (axis : Nat) (bits : List Bool) : Prop :=
  ∃ (pre : List (List Bool)) (selected : List Bool) (rest : List (List Bool)),
    pre.length = axis ∧ bits = encodeRecords (pre++selected::rest)

def Effect (axis : Nat) (bits : List Bool) (a b : Data) : Prop :=
  b.stacks 7 = true::(Encoding.frame (pick axis bits) ++ a.stacks 7)

def rowCost (axis : Nat) (bits : List Bool) : Nat := 40*(bits.length+axis+1)+41

theorem callback_contract (axis : Nat) :
    RecordPrograms.CallbackContractWithOn ports callback (fun _ => false)
      (rowCost axis) (Invariant axis) (Effect axis) (ValidRow axis) := by
  intro bits tail base valid inv
  obtain ⟨pre,selected,rest,hpre,rfl⟩ := valid
  subst axis
  let payload := encodeRecords (pre++selected::rest)
  let d := RecordPrograms.state ports base false true false tail payload.reverse
  let view := projectState rowRegs rowStacks d
  have frame (i : Fin 8) (h0 : i ≠ 0) (h1 : i ≠ 1) :
      d.stacks i = base.stacks i :=
    RecordPrograms.state_stack_frame ports base false true false tail payload.reverse i h0 h1
  rcases inv with ⟨h2,h3,h4,h5,h6⟩
  have ready : RowReady payload pre.length (base.stacks 7) view := by
    constructor
    · exact RecordPrograms.state_payload ports base false true false tail payload.reverse
    · exact (frame 2 (by decide) (by decide)).trans h2
    · exact (frame 3 (by decide) (by decide)).trans h3
    · exact (frame 4 (by decide) (by decide)).trans h4
    · exact (frame 5 (by decide) (by decide)).trans h5
    · exact (frame 6 (by decide) (by decide)).trans h6
    · exact frame 7 (by decide) (by decide)
  obtain ⟨t,e,ht,he,e0,e1,e2,e3,e4,e5,e6⟩ :=
    rowCommand_eval pre selected rest (base.stacks 7) view ready
  let next := embedState rowRegs rowStacks d e
  have hrun := eval_liftCommand_from_state rowCommand 0 6 rowRegs rowStacks d
    rowRegs_inj rowStacks_inj he
  have nf (i : Fin 7) : next.stacks (rowStacks i) = e.stacks i :=
    embedState_stack rowRegs rowStacks d e rowStacks_inj i
  have n0 : next.stacks 0 = tail := by
    have h : next.stacks 0 = d.stacks 0 := by
      apply embedState_stack_frame
      rintro ⟨j,hj⟩
      exact (Fin.succ_ne_zero j) hj
    exact h.trans (RecordPrograms.state_source ports base false true false tail payload.reverse)
  have nr (i : Fin 8) (hi : ∀ j, rowRegs j ≠ i) : next.regs i = d.regs i := by
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  have hself : RecordPrograms.state ports next false true false tail [] = next := by
    apply RecordPrograms.state_eq_self
    · exact (nr 5 (by decide)).trans (RecordPrograms.state_tag ports base false true false tail payload.reverse)
    · exact (nr 6 (by decide)).trans (RecordPrograms.state_present ports base false true false tail payload.reverse)
    · exact (nr 7 (by decide)).trans (RecordPrograms.state_found ports base false true false tail payload.reverse)
    · exact n0
    · exact (nf 0).trans e0
  refine ⟨t+1,next,?_,?_,?_,?_⟩
  · unfold rowCost
    omega
  · exact ⟨(nf 1).trans e1,(nf 2).trans e2,(nf 3).trans e3,(nf 4).trans e4,(nf 5).trans e5⟩
  · unfold Effect
    rw [pick_encoded]
    exact (nf 6).trans e6
  · change Eval callback (t+1) d (RecordPrograms.state ports next false true false tail [])
    rw [hself]
    exact hrun

def scan : Code := RecordPrograms.iterate ports callback

private theorem unread_false (rs : List (List Bool)) (suffix : List Bool) :
    RecordPrograms.unread (fun _ => false) rs suffix = suffix := by
  induction rs with
  | nil => rfl
  | cons b bs ih => simpa [RecordPrograms.unread] using ih

private theorem pickFold (axis : Nat) (rs acc : List (List Bool)) :
    rs.foldl (fun a bits => pick axis bits :: a) acc =
      (rs.map (pick axis)).reverse ++ acc := by
  induction rs generalizing acc with
  | nil => rfl
  | cons b bs ih => simp [ih,List.reverse_cons,List.append_assoc]

private theorem prependFold (axis : Nat) (rs acc : List (List Bool)) :
    rs.foldl (fun a bits => true::(Encoding.frame (pick axis bits) ++ a))
      (encodeRecords acc) = encodeRecords ((rs.map (pick axis)).reverse++acc) := by
  induction rs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    change bs.foldl (fun a bits => true::(Encoding.frame (pick axis bits)++a))
      (encodeRecords (pick axis b::acc)) = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

/-- Every row is visited; no callback can stop the iterator early.
The selected records are accumulated in reverse order, ready for the
existing linear record-order restoration command. -/
theorem scan_eval (axis : Nat) (rows acc : List (List Bool)) (suffix : List Bool)
    (d : Data) (hs : d.stacks 0 = encodeRecords rows++suffix)
    (hp : d.stacks 1 = []) (hi : Invariant axis d)
    (ho : d.stacks 7 = encodeRecords acc)
    (valid : ∀ bits ∈ rows, ValidRow axis bits) :
    ∃ t next, t ≤ 3+RecordPrograms.budget (rowCost axis) rows ∧
      Eval scan t d next ∧ next.stacks 0 = suffix ∧ next.stacks 1 = [] ∧
      Invariant axis next ∧
      next.stacks 7 = encodeRecords ((rows.map (pick axis)).reverse++acc) := by
  obtain ⟨t,base,ht,hbase,hvis,he⟩ :=
    RecordPrograms.iterate_run_with_on ports callback (fun _ => false) (rowCost axis)
      (Invariant axis) (Effect axis) (ValidRow axis) (callback_contract axis)
      rows suffix d valid hi (d.regs 5) (d.regs 6) (d.regs 7)
  have hself := RecordPrograms.state_eq_self ports d (d.regs 5) (d.regs 6) (d.regs 7)
    (encodeRecords rows++suffix) [] rfl rfl rfl hs hp
  rw [hself] at he
  let next := RecordPrograms.state ports base false true
    (rows.any fun _ => false) (RecordPrograms.unread (fun _ => false) rows suffix) []
  have hout := hvis.fold_of_false (fun _ _ => rfl) (fun a => a.stacks 7)
    (fun a bits => true::(Encoding.frame (pick axis bits)++a)) (fun _ _ _ h => h)
  rw [ho,prependFold] at hout
  have frame (i : Fin 8) (h0 : i ≠ 0) (h1 : i ≠ 1) :
      next.stacks i = base.stacks i :=
    RecordPrograms.state_stack_frame ports base false true
      (rows.any fun _ => false) (RecordPrograms.unread (fun _ => false) rows suffix) [] i h0 h1
  refine ⟨t,next,ht,he,?_,?_,?_,?_⟩
  · change (RecordPrograms.state ports base false true _ _ []).stacks ports.source = _
    rw [RecordPrograms.state_source,unread_false]
  · exact RecordPrograms.state_payload ports base _ _ _ _ _
  · rcases hbase with ⟨h2,h3,h4,h5,h6⟩
    exact ⟨(frame 2 (by decide) (by decide)).trans h2,
      (frame 3 (by decide) (by decide)).trans h3,
      (frame 4 (by decide) (by decide)).trans h4,
      (frame 5 (by decide) (by decide)).trans h5,
      (frame 6 (by decide) (by decide)).trans h6⟩
  · exact (frame 7 (by decide) (by decide)).trans hout

#print axioms rowCommand_eval
#print axioms callback_contract
#print axioms scan_eval
end GIR.Complexity.ProducerCoordinateColumn
