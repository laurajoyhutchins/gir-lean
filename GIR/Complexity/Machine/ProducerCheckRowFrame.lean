import GIR.Complexity.Machine.ProducerFrameMachine
import GIR.Complexity.Machine.ProducerLocalCheckSpec
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Write the guard's exact three-field row format with physical record
cons operations. The right and left selector words must be generated
by the occurrence scan, and the flags by the live label comparison.
No host-side encoding is used in the command. Visiting rows in forward
block/key order and prepending right, left, flags yields reverse row
order with the original order within each row. -/
namespace GIR.Complexity.ProducerCheckRowFrame
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding ProducerFramingBudget
open ProducerLocalCheckSpec ProducerControl (radixWord)
open SubexpNormalizeProgram (filterState)

abbrev Data := State 3 6
abbrev Code := Cmd 3 6

/-- Stack 0: reverse right word; 1: reverse left word; 2: reverse flags;
3: accumulated check archive; 4 and 5: preserved caller words. -/
def fieldPorts (src : Fin 3) : Fin 4 → Fin 6 :=
  ![4,5,3,Fin.castAdd 3 src]

theorem fieldPorts_inj (src : Fin 3) : Function.Injective (fieldPorts src) := by
  fin_cases src <;> decide

def prepend (src : Fin 3) : Code :=
  liftCommand ProducerFrameMachine.recordCons 3 2 id (fieldPorts src)

theorem prepend_eval (src : Fin 3) (bits : List Bool) (acc : List (List Bool))
    (d : Data) (hs : d.stacks (Fin.castAdd 3 src) = bits.reverse)
    (ha : d.stacks 3 = encodeRecords acc) :
    ∃ e, Eval (prepend src) (recordWriteSteps bits+1) d e ∧
      e.stacks (Fin.castAdd 3 src) = [] ∧
      e.stacks 3 = encodeRecords (bits::acc) ∧
      (∀ i : Fin 6, i ≠ Fin.castAdd 3 src → i ≠ 3 → e.stacks i = d.stacks i) := by
  let st := fieldPorts src
  let v := d.regs 0
  let p := d.regs 1
  let flag := d.regs 2
  let source := d.stacks 4
  let work := d.stacks 5
  have hp : projectState id st d = filterState v p flag source work (encodeRecords acc) bits.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i
      fin_cases i <;> first | exact rfl | exact ha | exact hs
  let out := filterState true false flag source work (encodeRecords (bits::acc)) []
  let e := embedState id st d out
  have h := ProducerFrameMachine.recordCons_eval bits source work (encodeRecords acc) v p flag
  rw [← hp] at h
  have ht : Eval (prepend src) (recordWriteSteps bits+1) d e :=
    eval_liftCommand_from_state ProducerFrameMachine.recordCons 3 2 id st d
      Function.injective_id (fieldPorts_inj src) h
  have hstack (i : Fin 4) : e.stacks (st i) = out.stacks i :=
    embedState_stack id st d out (fieldPorts_inj src) i
  refine ⟨e,ht,hstack 3,hstack 2,?_⟩
  intro i hi hj
  by_cases h4 : i = 4
  · subst i
    exact hstack 0
  by_cases h5 : i = 5
  · subst i
    exact hstack 1
  apply embedState_stack_frame
  rintro ⟨j,hj'⟩
  fin_cases j
  · exact h4 hj'.symm
  · exact h5 hj'.symm
  · exact hj hj'.symm
  · exact hi hj'.symm

def command : Code := .seq (prepend 0) (.seq (prepend 1) (prepend 2))

def allowance (r : CheckRow) : Nat :=
  recordWriteSteps (encodeRecords (r.rightIds.map radixWord))+1+
  (recordWriteSteps (encodeRecords (r.leftIds.map radixWord))+1+
    (recordWriteSteps [r.left,r.right]+1))

/-- One real measured row write, with all previous fields preserved
in the archive. No deduplication or sorting of occurrence IDs. -/
theorem command_eval (r : CheckRow) (acc : List (List Bool)) (d : Data)
    (hr : d.stacks 0 = (encodeRecords (r.rightIds.map radixWord)).reverse)
    (hl : d.stacks 1 = (encodeRecords (r.leftIds.map radixWord)).reverse)
    (hf : d.stacks 2 = [r.right,r.left])
    (ha : d.stacks 3 = encodeRecords acc) :
    ∃ e, Eval command (allowance r) d e ∧
      e.stacks 3 = encodeRecords (r.fields++acc) ∧
      e.stacks 0 = [] ∧ e.stacks 1 = [] ∧ e.stacks 2 = [] ∧
      e.stacks 4 = d.stacks 4 ∧ e.stacks 5 = d.stacks 5 := by
  let right := encodeRecords (r.rightIds.map radixWord)
  let left := encodeRecords (r.leftIds.map radixWord)
  obtain ⟨a,ha',ar,aa,af⟩ := prepend_eval 0 right acc d hr ha
  have al : a.stacks 1 = left.reverse := (af 1 (by decide) (by decide)).trans hl
  obtain ⟨b,hb,bl,ba,bf⟩ := prepend_eval 1 left (right::acc) a al aa
  have bflags : b.stacks 2 = ([r.left,r.right] : List Bool).reverse := by
    rw [bf 2 (by decide) (by decide),af 2 (by decide) (by decide),hf]
    rfl
  obtain ⟨e,hc,ef,ea,ep⟩ := prepend_eval 2 [r.left,r.right] (left::right::acc) b bflags ba
  refine ⟨e,ha'.seq (hb.seq hc),ea,?_,?_,ef,?_,?_⟩
  · exact (ep 0 (by decide) (by decide)).trans ((bf 0 (by decide) (by decide)).trans ar)
  · exact (ep 1 (by decide) (by decide)).trans bl
  · exact (ep 4 (by decide) (by decide)).trans ((bf 4 (by decide) (by decide)).trans (af 4 (by decide) (by decide)))
  · exact (ep 5 (by decide) (by decide)).trans ((bf 5 (by decide) (by decide)).trans (af 5 (by decide) (by decide)))

/-- The cost includes all three linked writer invocations. -/
theorem allowance_eq (r : CheckRow) :
    allowance r = 5*((encodeRecords (r.rightIds.map radixWord)).length+
      (encodeRecords (r.leftIds.map radixWord)).length)+34 := by
  unfold allowance recordWriteSteps
  simp only [List.length_cons,List.length_nil]
  omega

/-- Prepending whole row fields in forward visitation order is exactly
the reverse-row archive consumed by the local-check loop. -/
theorem rowOrder (rs : List CheckRow) (acc : List (List Bool)) :
    rs.foldl (fun a r => r.fields++a) acc = rs.reverse.flatMap CheckRow.fields++acc := by
  induction rs generalizing acc with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons,ih,List.reverse_cons,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

#print axioms prepend_eval
#print axioms command_eval
#print axioms allowance_eq
#print axioms rowOrder
end GIR.Complexity.ProducerCheckRowFrame
