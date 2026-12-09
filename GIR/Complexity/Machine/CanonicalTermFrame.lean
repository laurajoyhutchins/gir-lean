import GIR.Complexity.Machine.ProducerFrameMachine
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.CanonicalWordProgram
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! Canonical term construction from actual unsigned bits, a sign register
and an already framed coordinate word. Normalize the magnitude, move it
in reverse order to the header writer, then emit the exact term payload.
No semantic encoder is executed. Coordinate generation and routing from
the retrieval output remain explicit caller obligations. -/
namespace GIR.Complexity.CanonicalTermFrame
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding BinaryArithmetic
open SubexpNormalizeProgram (filterState)

abbrev Data := StructuredProgram.State 4 5
abbrev Code := Cmd 4 5

def normRegs : Fin 3 ↪ Fin 4 := ⟨Fin.castAdd 1,Fin.castAdd_injective 3 1⟩
def normStacks : Fin 3 ↪ Fin 5 := ⟨Fin.castAdd 2,Fin.castAdd_injective 3 2⟩
def headerRegs : Fin 3 → Fin 4 := ![0,1,3]
def headerStacks : Fin 4 → Fin 5 := ![0,1,4,3]
theorem headerRegs_inj : Function.Injective headerRegs := by decide
theorem headerStacks_inj : Function.Injective headerStacks := by decide

def normalize : Code := .call
  (ProgramLinking.liftProgram CanonicalWordProgram.normalizeUnsignedProgram normRegs normStacks)
def reverseMagnitude : Code := .call (StackRoutines.transferProgram 0 3 0 1)
def header : Code := liftCommand ProducerFrameMachine.termHeader 3 2 headerRegs headerStacks
def command : Code := .seq normalize (.seq reverseMagnitude header)

theorem normalized_width (w : List Bool) :
    (binaryNat (toNat w)).length ≤ w.length+1 := by
  rw [← CounterPrograms.value_eq_toNat,← CanonicalWordProgram.normalized_eq_binaryNat]
  unfold CanonicalWordProgram.normalized CanonicalWordProgram.nonemptyWord
  split
  · simp
  · rw [List.length_reverse]
    have h := CanonicalWordProgram.dropZeroes_length w.reverse
    rw [List.length_reverse] at h
    omega

theorem normalize_eval (d : Data) (h1 : d.stacks 1 = []) (h2 : d.stacks 2 = []) :
    ∃ t e, Eval normalize t d e ∧ t ≤ 17*(d.stacks 0).length+29 ∧
      e.stacks = Function.update d.stacks 0 (binaryNat (toNat (d.stacks 0))) ∧
      e.regs 3 = d.regs 3 := by
  let a := CanonicalWordProgram.state (d.regs ∘ normRegs) (d.stacks 0) []
  have ha : embedState normRegs normStacks d a = d := by
    apply embedState_eq_of_ports normRegs normStacks d d a normRegs.injective normStacks.injective
    · intro i; rfl
    · intro i hi; rfl
    · intro i; fin_cases i
      · rfl
      · exact h1
      · exact h2
    · intro i hi; rfl
  obtain ⟨t,ht,he⟩ := CanonicalWordProgram.normalizeUnsigned_call normRegs normStacks d
    (d.regs ∘ normRegs) (d.stacks 0)
  let b := CanonicalWordProgram.state CanonicalWordProgram.zeroRegs
    (binaryNat (CounterPrograms.value (d.stacks 0))) []
  let e := embedState normRegs normStacks d b
  change Eval normalize t (embedState normRegs normStacks d a) e at he
  rw [ha] at he
  refine ⟨t,e,he,ht,?_,?_⟩
  · funext i
    fin_cases i
    · change (embedState normRegs normStacks d b).stacks (normStacks 0) =
        binaryNat (toNat (d.stacks 0))
      rw [embedState_stack normRegs normStacks d b normStacks.injective 0]
      change binaryNat (CounterPrograms.value (d.stacks 0)) = binaryNat (toNat (d.stacks 0))
      rw [CounterPrograms.value_eq_toNat]
    · exact (embedState_stack normRegs normStacks d b normStacks.injective 1).trans h1.symm
    · exact (embedState_stack normRegs normStacks d b normStacks.injective 2).trans h2.symm
    · exact embedState_stack_frame normRegs normStacks d b 3 (by decide)
    · exact embedState_stack_frame normRegs normStacks d b 4 (by decide)
  · exact embedState_register_frame normRegs normStacks d b 3 (by decide)

/-- Given the real coordinate word and correct sign, canonical framing
uses only the actual raw magnitude length. In particular zero is encoded
by the canonical binary word, not by the empty magnitude. -/
theorem command_eval (d : Data) (e : Exponent) (c : Int)
    (h1 : d.stacks 1 = []) (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = [])
    (hm : toNat (d.stacks 0) = c.natAbs)
    (hs : d.regs 3 = decide (c < 0))
    (hk : d.stacks 4 = encodeRecords (e.map binaryNat)) :
    ∃ t out, Eval command t d out ∧ t ≤ 25*(d.stacks 0).length+50 ∧
      out.stacks 4 = (termWords binaryNat (e,c)).payload ∧
      (∀ i : Fin 5, i ≠ 4 → out.stacks i = []) := by
  let w := termWords binaryNat (e,c)
  obtain ⟨n,a,hn,ht,ha,har⟩ := normalize_eval d h1 h2
  have ha0 : a.stacks 0 = w.magnitude := by simp [ha,hm,w,termWords]
  have ha3 : a.stacks 3 = [] := by simp [ha,h3]
  let b : Data := ⟨readRegs a.regs 0 1 none,StackRoutines.transferStacks 0 3 a.stacks⟩
  have hb : Eval reverseMagnitude (3*(a.stacks 0).length+3) a b :=
    .call _ (ListRegisterProgram.transfer_run 0 3 0 1 (by decide) (by decide) a.regs a.stacks)
  have hb0 : b.stacks 0 = [] := by simp [b,StackRoutines.transferStacks]
  have hb1 : b.stacks 1 = [] := by simp [b,StackRoutines.transferStacks,ha,h1]
  have hb2 : b.stacks 2 = [] := by simp [b,StackRoutines.transferStacks,ha,h2]
  have hb3 : b.stacks 3 = w.magnitude.reverse := by
    simp [b,StackRoutines.transferStacks,ha0,ha3]
  have hb4 : b.stacks 4 = encodeRecords w.coordinates := by
    simp [b,StackRoutines.transferStacks,ha,hk,w,termWords]
  have hbSign : b.regs 3 = w.negative := by simp [b,readRegs,har,hs,w,termWords]
  let src := filterState (b.regs 0) (b.regs 1) w.negative [] []
    (encodeRecords w.coordinates) w.magnitude.reverse
  let dst := filterState true true w.negative [] [] w.payload []
  have hsrc : projectState headerRegs headerStacks b = src := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [src,filterState,projectState,headerRegs,hbSign]
    · funext i
      fin_cases i <;> simp [src,filterState,projectState,headerStacks,hb0,hb1,hb3,hb4]
  have hheader := ProducerFrameMachine.termHeader_eval w [] [] (b.regs 0) (b.regs 1)
  change Eval ProducerFrameMachine.termHeader _ src dst at hheader
  rw [← hsrc] at hheader
  let out := embedState headerRegs headerStacks b dst
  have hout : Eval header (5*w.magnitude.length+10) b out :=
    eval_liftCommand_from_state ProducerFrameMachine.termHeader 3 2 headerRegs headerStacks b
      headerRegs_inj headerStacks_inj hheader
  have hwidth : w.magnitude.length ≤ (d.stacks 0).length+1 := by
    rw [← ha0]
    simpa [ha] using normalized_width (d.stacks 0)
  refine ⟨n+((3*(a.stacks 0).length+3)+(5*w.magnitude.length+10)),out,hn.seq (hb.seq hout),?_,?_,?_⟩
  · rw [ha0]
    omega
  · exact embedState_stack headerRegs headerStacks b dst headerStacks_inj 2
  · intro i hi
    fin_cases i
    · exact embedState_stack headerRegs headerStacks b dst headerStacks_inj 0
    · exact embedState_stack headerRegs headerStacks b dst headerStacks_inj 1
    · exact (embedState_stack_frame headerRegs headerStacks b dst 2 (by decide)).trans hb2
    · exact embedState_stack headerRegs headerStacks b dst headerStacks_inj 3
    · exact (hi rfl).elim

#print axioms normalized_width
#print axioms normalize_eval
#print axioms command_eval
end GIR.Complexity.CanonicalTermFrame
