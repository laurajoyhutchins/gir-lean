import GIR.Complexity.Machine.ClusterProducerReset
import GIR.Complexity.Machine.ProducerFrameMachine

/-! Construct the persistent positive scalar archive once, from the live
unary width word. The unit generator and the record writer are the same
fixed machines used by the signed accumulator and the stream producer.
No host-side serialization is an input to this command. -/
namespace GIR.Complexity.ClusterUnitArchive
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open ClusterProducerReset (Data Code)

def unitRegs : Fin 4 → Fin 145 := ![143,144,142,71]
def unitStacks : Fin 3 → Fin 110 := ![53,54,107]
def writerRegs : Fin 3 → Fin 145 := ![143,144,142]
def writerStacks : Fin 4 → Fin 110 := ![53,54,109,107]
theorem unitRegs_inj : Function.Injective unitRegs := by decide
theorem unitStacks_inj : Function.Injective unitStacks := by decide
theorem writerRegs_inj : Function.Injective writerRegs := by decide
theorem writerStacks_inj : Function.Injective writerStacks := by decide

def seed : Code := .seq ClusterProducerReset.setPositive (RecordPrograms.atom (.push 109 71))
def copyWidth : Code := .call (StackRoutines.copyProgram 52 53 54 143 144)
def generate : Code := liftCommand SignedUnitRecord.command 0 2 unitRegs unitStacks
def writeUnit : Code := liftCommand ProducerFrameMachine.recordCons 3 2 writerRegs writerStacks
def command : Code := .seq seed (.seq copyWidth (.seq generate writeUnit))
def allowance (W : Nat) : Nat := 49*W+70

theorem seed_eval (d : Data) (h109 : d.stacks 109 = []) :
    ∃ a, Eval seed 2 d a ∧ a.regs = Function.update d.regs 71 false ∧
      a.stacks = Function.update d.stacks 109 [false] := by
  let b := (StructuredProgram.Atom.set (71 : Fin 145) false).eval d
  let a := (StructuredProgram.Atom.push (109 : Fin 110) 71).eval b
  refine ⟨a,(Eval.base (StructuredProgram.Eval.atom _ d)).seq
    (Eval.base (StructuredProgram.Eval.atom _ b)),?_,?_⟩
  · rfl
  · funext i
    by_cases hi : i = 109 <;> simp [a,b,StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,h109,hi]

theorem copyWidth_eval (d : Data) (h53 : d.stacks 53 = []) (h54 : d.stacks 54 = []) :
    ∃ a, Eval copyWidth (7*(d.stacks 52).length+5) d a ∧
      a.stacks = Function.update d.stacks 53 (d.stacks 52) ∧
      a.regs = readRegs d.regs 143 144 none := by
  let a : Data := ⟨readRegs d.regs 143 144 none,StackRoutines.copyStacks 52 53 d.stacks⟩
  refine ⟨a,.call _ (ListRegisterProgram.copy_run 52 53 54 143 144
    (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h54),?_,rfl⟩
  funext i
  by_cases hi : i = 53
  · subst i; simp [a,StackRoutines.copyStacks,h53]
  · simp [a,StackRoutines.copyStacks,hi]

def unitPayload (W : Nat) : List Bool :=
  MeasuredPolynomialFold.encodeTerm (MeasuredPolynomialAccumulation.unit W 1)

theorem payload_length_le (W : Nat) : (unitPayload W).length ≤ 4*W+5 := by
  change (termWords binaryNat (List.replicate W 0,(1 : Int))).payload.length ≤ _
  rw [TermWords.payload_length]
  change 2*(binaryNat 1).length +
    2*((List.replicate W (0 : Nat)).map binaryNat |>.map List.length).sum +
    2*((List.replicate W (0 : Nat)).map binaryNat).length+3 ≤ _
  have hzero : (binaryNat 0).length = 1 := by decide
  have hone : (binaryNat 1).length = 1 := by decide
  have hs : (List.replicate W (1 : Nat)).sum = W := by
    induction W with
    | zero => rfl
    | succ W ih => simp only [List.replicate_succ,List.sum_cons,ih]; omega
  simp only [List.map_replicate,List.length_replicate,hzero,hone,hs]
  omega

theorem unit_archive_eq (W : Nat) :
    true :: (Encoding.frame (unitPayload W) ++ [false]) = FactorListFold.encode (scalar W 1) := by
  rfl

/-- Starting with empty work and archive ports and the live unary width,
construct the singleton polynomial archive. All other stacks, including
the width and both arithmetic workspaces, are preserved exactly. -/
theorem command_eval (W : Nat) (d : Data)
    (hw : d.stacks 52 = List.replicate W true)
    (h53 : d.stacks 53 = []) (h54 : d.stacks 54 = [])
    (h107 : d.stacks 107 = []) (h109 : d.stacks 109 = []) :
    ∃ n e, Eval command n d e ∧ n ≤ allowance W ∧
      e.stacks 109 = FactorListFold.encode (scalar W 1) ∧
      (∀ i : Fin 110, i ≠ 109 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 145, i ≠ 71 → i ≠ 142 → i ≠ 143 → i ≠ 144 → e.regs i = d.regs i) := by
  obtain ⟨a,ha,har,has⟩ := seed_eval d h109
  obtain ⟨b,hb,hbs,hbr⟩ := copyWidth_eval a (by simp [has,h53]) (by simp [has,h54])
  let u := projectState unitRegs unitStacks b
  have hu0 : u.stacks 0 = List.replicate W true := by
    change b.stacks 53 = _
    simp [hbs,has,hw]
  have hu1 : u.stacks 1 = [] := by change b.stacks 54 = _; simp [hbs,has,h54]
  have hu2 : u.stacks 2 = [] := by change b.stacks 107 = _; simp [hbs,has,h107]
  have hus : u.regs 3 = decide ((1 : Int) < 0) := by
    change b.regs 71 = _
    simp [hbr,har,readRegs]
  obtain ⟨m,v,hv,hm,hv0,hv1,hv2⟩ :=
    SignedUnitRecord.command_eval W 1 u (by decide) hus hu0 hu1 hu2
  let c := embedState unitRegs unitStacks b v
  have hc := eval_liftCommand_from_state SignedUnitRecord.command 0 2
    unitRegs unitStacks b unitRegs_inj unitStacks_inj hv
  have hst (i : Fin 3) : c.stacks (unitStacks i) = v.stacks i :=
    embedState_stack unitRegs unitStacks b v unitStacks_inj i
  have hc53 : c.stacks 53 = [] := (hst 0).trans hv0
  have hc54 : c.stacks 54 = [] := (hst 1).trans hv1
  have hc107 : c.stacks 107 = (unitPayload W).reverse := (hst 2).trans hv2
  have hcframe (i : Fin 110) (h53' : i ≠ 53) (h54' : i ≠ 54) (h107' : i ≠ 107) :
      c.stacks i = a.stacks i := by
    rw [show c.stacks i = b.stacks i from by
      apply embedState_stack_frame
      rintro ⟨j,hj⟩
      fin_cases j
      · exact h53' hj.symm
      · exact h54' hj.symm
      · exact h107' hj.symm,hbs,Function.update_of_ne h53']
  have hc109 : c.stacks 109 = [false] := by
    rw [hcframe 109 (by decide) (by decide) (by decide),has,Function.update_self]
  let w := unitPayload W
  let out := SubexpNormalizeProgram.filterState true false (c.regs 142)
    [] [] (true :: (Encoding.frame w ++ [false])) []
  have hproj : projectState writerRegs writerStacks c =
      SubexpNormalizeProgram.filterState (c.regs 143) (c.regs 144) (c.regs 142)
        [] [] [false] w.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i
      fin_cases i
      · exact hc53
      · exact hc54
      · exact hc109
      · exact hc107
  have hd := ProducerFrameMachine.recordCons_eval w [] [] [false]
    (c.regs 143) (c.regs 144) (c.regs 142)
  rw [← hproj] at hd
  let e := embedState writerRegs writerStacks c out
  have he := eval_liftCommand_from_state ProducerFrameMachine.recordCons 3 2
    writerRegs writerStacks c writerRegs_inj writerStacks_inj hd
  have heStack (i : Fin 4) : e.stacks (writerStacks i) = out.stacks i :=
    embedState_stack writerRegs writerStacks c out writerStacks_inj i
  refine ⟨_,e,ha.seq (hb.seq (hc.seq he)),?_,?_,?_,?_⟩
  · have hlen : (a.stacks 52).length = W := by simp [has,hw]
    rw [hlen]
    unfold SignedUnitRecord.allowance at hm
    have hW := payload_length_le W
    change w.length ≤ 4*W+5 at hW
    unfold allowance ProducerFramingBudget.recordWriteSteps
    omega
  · exact (heStack 2).trans (unit_archive_eq W)
  · intro i hi
    by_cases h53' : i = 53
    · subst i; exact (heStack 0).trans h53.symm
    by_cases h54' : i = 54
    · subst i; exact (heStack 1).trans h54.symm
    by_cases h107' : i = 107
    · subst i; exact (heStack 3).trans h107.symm
    rw [show e.stacks i = c.stacks i from by
      apply embedState_stack_frame
      rintro ⟨j,hj⟩
      fin_cases j
      · exact h53' hj.symm
      · exact h54' hj.symm
      · exact hi hj.symm
      · exact h107' hj.symm,
      hcframe i h53' h54' h107',has,Function.update_of_ne hi]
  · intro i h71 h142 h143 h144
    have hframe₁ : e.regs i = c.regs i := by
      apply embedState_register_frame
      rintro ⟨j,hj⟩
      fin_cases j
      · exact h143 hj.symm
      · exact h144 hj.symm
      · exact h142 hj.symm
    have hframe₂ : c.regs i = b.regs i := by
      apply embedState_register_frame
      rintro ⟨j,hj⟩
      fin_cases j
      · exact h143 hj.symm
      · exact h144 hj.symm
      · exact h142 hj.symm
      · exact h71 hj.symm
    rw [hframe₁,hframe₂,hbr,StackRoutines.readRegs_frame _ _ _ _ none h143 h144,
      har,Function.update_of_ne h71]

#print axioms unit_archive_eq
#print axioms command_eval
end GIR.Complexity.ClusterUnitArchive
