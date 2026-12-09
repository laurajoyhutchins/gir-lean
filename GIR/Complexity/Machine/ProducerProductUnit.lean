import GIR.Complexity.Machine.SignedUnitRecord
import GIR.Complexity.Machine.ProducerFrameMachine

/-! Initialize a product accumulator to the actual multiplicative unit.
Port 0 holds the preserved unary width, 1 its consumed copy, 2 coordinate
and copy scratch, 3 the reversed term, and 4 the empty record archive.
No semantic serializer is called by the executable command. -/
namespace GIR.Complexity.ProducerProductUnit
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open SubexpNormalizeProgram (filterState)
open MeasuredPolynomialFold (encodeTerm)
open MeasuredPolynomialAccumulation (unit)
open ProducerFramingBudget

abbrev Data := StructuredProgram.State 4 5
abbrev Code := Cmd 4 5

def genStacks : Fin 3 → Fin 5 := ![1,2,3]
def writeRegs : Fin 3 → Fin 4 := ![0,1,2]
def writeStacks : Fin 4 → Fin 5 := ![1,2,4,3]
theorem genStacks_inj : Function.Injective genStacks := by decide
theorem writeRegs_inj : Function.Injective writeRegs := by decide
theorem writeStacks_inj : Function.Injective writeStacks := by decide

def copyWidth : Code := .call (StackRoutines.copyProgram 0 1 2 0 1)
def setPositive : Code := .base (.atom (.set 3 false))
def generate : Code := liftCommand SignedUnitRecord.command 0 2 id genStacks
def emit : Code := liftCommand ProducerFrameMachine.recordCons 3 2 writeRegs writeStacks
def command : Code := .seq copyWidth (.seq setPositive (.seq generate emit))

theorem copyWidth_eval (d : Data) (h1 : d.stacks 1 = []) (h2 : d.stacks 2 = []) :
    ∃ e, Eval copyWidth (7*(d.stacks 0).length+5) d e ∧
      e.stacks = Function.update d.stacks 1 (d.stacks 0) := by
  let e : Data := ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 0 1 d.stacks⟩
  refine ⟨e,.call _ (ListRegisterProgram.copy_run 0 1 2 0 1
    (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h2),?_⟩
  funext i
  by_cases hi : i = 1
  · subst i; simp [e,StackRoutines.copyStacks,h1]
  · simp [e,StackRoutines.copyStacks,hi]

theorem setPositive_eval (d : Data) :
    ∃ e, Eval setPositive 1 d e ∧ e.stacks = d.stacks ∧ e.regs 3 = false := by
  let e := (StructuredProgram.Atom.set (3 : Fin 4) false).eval d
  exact ⟨e,.base (.atom _ _),rfl,by
    simp [e,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr]⟩

theorem scalar_one (W : Nat) : scalar W 1 = [unit W 1] := by
  rfl

theorem unit_length (W : Nat) : (encodeTerm (unit W 1)).length = 4*W+5 := by
  have hs : (List.replicate W (1 : Nat)).sum = W := by
    induction W with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  have hz : (binaryNat 0).length = 1 := by decide
  have ho : (binaryNat 1).length = 1 := by decide
  unfold encodeTerm
  rw [TermWords.payload_length]
  simp [termWords,unit,List.map_replicate,List.length_replicate,hz,ho,hs] <;> omega

/-- The actual scalar-one record is generated and framed onto the
existing empty accumulator. The width is preserved and all scratch is
empty on return. The complete bound is linear in the runtime width. -/
theorem command_eval (W : Nat) (d : Data)
    (h0 : d.stacks 0 = List.replicate W true)
    (h1 : d.stacks 1 = []) (h2 : d.stacks 2 = [])
    (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = encodeRecords []) :
    ∃ t e, Eval command t d e ∧ t ≤ 49*W+69 ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧
      e.stacks 2 = [] ∧ e.stacks 3 = [] ∧
      e.stacks 4 = encodeRecords ((scalar W 1).map encodeTerm) := by
  obtain ⟨a,ha,has⟩ := copyWidth_eval d h1 h2
  obtain ⟨b,hb,hbs,hbr⟩ := setPositive_eval a
  let u := projectState id genStacks b
  have hu0 : u.stacks 0 = List.replicate W true := by
    change b.stacks 1 = _
    rw [hbs,has,Function.update_self,h0]
  have hu1 : u.stacks 1 = [] := by
    change b.stacks 2 = _
    simp [hbs,has,h2]
  have hu2 : u.stacks 2 = [] := by
    change b.stacks 3 = _
    simp [hbs,has,h3]
  have hus : u.regs 3 = decide ((1 : Int) < 0) := by
    exact hbr
  obtain ⟨n,v,hv,hn,hv0,hv1,hv2⟩ :=
    SignedUnitRecord.command_eval W 1 u (by decide) hus hu0 hu1 hu2
  let c := embedState id genStacks b v
  have hc := eval_liftCommand_from_state SignedUnitRecord.command 0 2 id genStacks
    b Function.injective_id genStacks_inj hv
  have hc0 : c.stacks 0 = d.stacks 0 := by
    rw [embedState_stack_frame id genStacks b v 0 (by decide),hbs,has]
    simp
  have hc1 : c.stacks 1 = [] :=
    (embedState_stack id genStacks b v genStacks_inj 0).trans hv0
  have hc2 : c.stacks 2 = [] :=
    (embedState_stack id genStacks b v genStacks_inj 1).trans hv1
  have hc3 : c.stacks 3 = (encodeTerm (unit W 1)).reverse :=
    (embedState_stack id genStacks b v genStacks_inj 2).trans hv2
  have hc4 : c.stacks 4 = encodeRecords [] := by
    rw [embedState_stack_frame id genStacks b v 4 (by decide),hbs,has]
    simpa using h4
  let bits := encodeTerm (unit W 1)
  let x := c.regs 0
  let y := c.regs 1
  let z := c.regs 2
  have hw : projectState writeRegs writeStacks c =
      filterState x y z [] [] (encodeRecords []) bits.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i
      · exact hc1
      · exact hc2
      · exact hc4
      · exact hc3
  let out := filterState true false z [] [] (encodeRecords [bits]) []
  have he : Eval ProducerFrameMachine.recordCons (recordWriteSteps bits)
      (projectState writeRegs writeStacks c) out := by
    rw [hw]
    exact ProducerFrameMachine.recordCons_eval bits [] [] (encodeRecords []) x y z
  let e := embedState writeRegs writeStacks c out
  have hf := eval_liftCommand_from_state ProducerFrameMachine.recordCons 3 2
    writeRegs writeStacks c writeRegs_inj writeStacks_inj he
  refine ⟨_,e,ha.seq (hb.seq (hc.seq hf)),?_,?_,?_,?_,?_,?_⟩
  · rw [h0,List.length_replicate]
    have hL : bits.length = 4*W+5 := unit_length W
    unfold SignedUnitRecord.allowance at hn
    unfold recordWriteSteps
    omega
  · exact (embedState_stack_frame writeRegs writeStacks c out 0 (by decide)).trans hc0
  · exact embedState_stack writeRegs writeStacks c out writeStacks_inj 0
  · exact embedState_stack writeRegs writeStacks c out writeStacks_inj 1
  · exact embedState_stack writeRegs writeStacks c out writeStacks_inj 3
  · rw [scalar_one]
    exact embedState_stack writeRegs writeStacks c out writeStacks_inj 2

/-- Unit initialization changes only the row's accumulator word. The
actual measured multiplication readiness predicate follows from the
reset invariant and the physical frame theorem, without re-encoding
the state or assuming that scratch remains empty. -/
theorem ready_after_unit (W : Nat) (a e : PairReplay.Data)
    (hready : MeasuredPolynomialProduct.ready [] a [])
    (h0 : e.stacks 0 = encodeRecords ((scalar W 1).map encodeTerm))
    (hframe : ∀ i : Fin 52, i ≠ 0 → e.stacks i = a.stacks i) :
    MeasuredPolynomialProduct.ready [] e (scalar W 1) := by
  rcases hready with ⟨⟨_,h10,hlo,h36,hhi⟩,h35,h24,h46,h47,h48,h49,h50⟩
  have hv (i : Fin 46) (hi : i ≠ 0) :
      (PairReplay.view e).stacks i = (PairReplay.view a).stacks i := by
    change e.stacks (PairReplay.stackMap i) = a.stacks (PairReplay.stackMap i)
    apply hframe
    intro h
    apply hi
    exact Fin.ext (congrArg Fin.val h)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · change e.stacks 0 = encodeRecords (InsertionRecordIterator.records (scalar W 1))
    rw [h0]
    simp [InsertionRecordIterator.records,encodeTerm,List.map_map,Function.comp_def]
  · rw [hv 10 (by decide)]; exact h10
  · intro i hi h0' h10'
    rw [hv i h0']; exact hlo i hi h0' h10'
  · rw [hv 36 (by decide)]; exact h36
  · intro i hi h24' h35' h36'
    have hn : i ≠ 0 := by intro h; subst i; omega
    rw [hv i hn]; exact hhi i hi h24' h35' h36'
  · rw [hframe 35 (by decide)]; exact h35
  · rw [hframe 24 (by decide)]; exact h24
  · rw [hframe 46 (by decide)]; exact h46
  · rw [hframe 47 (by decide)]; exact h47
  · rw [hframe 48 (by decide)]; exact h48
  · rw [hframe 49 (by decide)]; exact h49
  · rw [hframe 50 (by decide)]; exact h50

#print axioms ready_after_unit

#print axioms scalar_one
#print axioms unit_length
#print axioms copyWidth_eval
#print axioms command_eval
end GIR.Complexity.ProducerProductUnit
