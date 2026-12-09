import GIR.Complexity.Machine.ProducerLocalCheckLoop

/-! Actual loaders for the physical row contract. The output state
equations record every modified stack and every preserved register.
All instructions, including the field tag and unary delimiter, are
counted. -/
namespace GIR.Complexity.ProducerLocalCheckLoop
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open ProducerControl

theorem readField_eval (bits tail : List Bool) (d : Data)
    (hs : d.stacks 11 = true::(Encoding.frame bits++tail))
    (hp : d.stacks 12 = []) :
    Eval readField (6*bits.length+5) d
      (RecordPrograms.state fieldPorts d false true (d.regs 15) tail bits.reverse) := by
  let v := d.regs 13
  let p := d.regs 14
  let f := d.regs 15
  have hself := RecordPrograms.state_eq_self fieldPorts d v p f
    (true::(Encoding.frame bits++tail)) [] rfl rfl rfl hs hp
  have he := RecordPrograms.pop_eval fieldPorts d v p f true (Encoding.frame bits++tail) []
  rw [hself] at he
  have hr := RecordPrograms.reader_eval fieldPorts d bits tail [] true true f
  rw [List.append_nil] at hr
  have h := he.seq hr
  rw [show 1+(6*bits.length+4) = 6*bits.length+5 by omega] at h
  exact h

theorem loadFlags_eval (left right : Bool) (tail : List Bool) (d : Data)
    (hs : d.stacks 11 = true::(Encoding.frame [left,right]++tail))
    (hp : d.stacks 12 = []) :
    ∃ e, Eval loadFlags 19 d e ∧ e.stacks 11 = tail ∧ e.stacks 12 = [] ∧
      e.regs 9 = left ∧ e.regs 10 = right ∧
      (∀ i, i ≠ 11 → i ≠ 12 → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 9 → i ≠ 10 → i ≠ 13 → i ≠ 14 → e.regs i = d.regs i) := by
  let a := RecordPrograms.state fieldPorts d false true (d.regs 15) tail [right,left]
  have ha : Eval readField 17 d a := readField_eval [left,right] tail d hs hp
  let b := (StructuredProgram.Atom.pop (12 : Fin 15) (10 : Fin 16) 14).eval a
  let e := (StructuredProgram.Atom.pop (12 : Fin 15) (9 : Fin 16) 14).eval b
  have hb : Eval (atom (.pop 12 10 14)) 1 a b := .base (.atom _ _)
  have he : Eval (atom (.pop 12 9 14)) 1 b e := .base (.atom _ _)
  refine ⟨e,ha.seq (hb.seq (he.seq (.base (.skip _)))),?_,?_,?_,?_,?_,?_⟩
  all_goals
    try intro i
    try intros
    simp (config := {zetaDelta := true}) [RecordPrograms.state,fieldPorts,
      StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
      execInstr,readRegs,Function.update_same,Function.update_noteq,*]

theorem loadArchive_eval (dst : Fin 15) (h11 : dst ≠ 11) (h12 : dst ≠ 12)
    (bits tail : List Bool) (d : Data)
    (hs : d.stacks 11 = true::(Encoding.frame bits++tail))
    (hp : d.stacks 12 = []) (hd : d.stacks dst = []) :
    ∃ e, Eval (loadArchive dst) (9*bits.length+8) d e ∧
      e.stacks 11 = tail ∧ e.stacks 12 = [] ∧ e.stacks dst = bits ∧
      (∀ i, i ≠ 11 → i ≠ 12 → i ≠ dst → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 13 → i ≠ 14 → e.regs i = d.regs i) := by
  let a := RecordPrograms.state fieldPorts d false true (d.regs 15) tail bits.reverse
  have ha := readField_eval bits tail d hs hp
  have a12 : a.stacks 12 = bits.reverse :=
    RecordPrograms.state_payload fieldPorts d false true (d.regs 15) tail bits.reverse
  have a11 : a.stacks 11 = tail :=
    RecordPrograms.state_source fieldPorts d false true (d.regs 15) tail bits.reverse
  have af (i : Fin 15) (hi : i ≠ 11) (hj : i ≠ 12) : a.stacks i = d.stacks i :=
    RecordPrograms.state_stack_frame fieldPorts d false true (d.regs 15) tail bits.reverse i hi hj
  let e : Data := ⟨readRegs a.regs 13 14 none,StackRoutines.transferStacks 12 dst a.stacks⟩
  have he : Eval (.call (StackRoutines.transferProgram 12 dst 13 14))
      (3*(a.stacks 12).length+3) a e :=
    .call _ (ListRegisterProgram.transfer_run 12 dst 13 14 h12.symm (by decide) a.regs a.stacks)
  simp only [a12,List.length_reverse] at he
  have h := ha.seq he
  rw [show 6*bits.length+5+(3*bits.length+3) = 9*bits.length+8 by omega] at h
  refine ⟨e,h,?_,?_,?_,?_,?_⟩
  · exact (StackRoutines.transferStacks_frame 12 dst 11 a.stacks (by decide) h11.symm).trans a11
  · exact StackRoutines.transferStacks_src 12 dst a.stacks h12.symm
  · change (StackRoutines.transferStacks 12 dst a.stacks) dst = _
    rw [StackRoutines.transferStacks_dst,a12,af dst h11 h12,hd,List.reverse_reverse,List.append_nil]
  · intro i hi hj hk
    exact (StackRoutines.transferStacks_frame 12 dst i a.stacks hj hk).trans (af i hi hj)
  · intro i hi hj
    have hr := StackRoutines.readRegs_frame a.regs 13 14 i none hi hj
    by_cases hf : i = 15
    · subst i
      exact hr.trans (RecordPrograms.state_found fieldPorts d false true (d.regs 15) tail bits.reverse)
    · exact hr.trans (RecordPrograms.state_register_frame fieldPorts d false true
        (d.regs 15) tail bits.reverse i hi hj hf)

/-- Clear the old tally, consume precisely one live digit, and leave
the rest of the controller cursor unchanged. -/
theorem loadDigit_eval (src dst : Fin 15) (hne : src ≠ dst)
    (n : Nat) (suffix : List Bool) (d : Data)
    (hs : d.stacks src = radixWord n++suffix) :
    ∃ e, Eval (loadDigit src dst) (2*(d.stacks dst).length+3*n+5) d e ∧
      e.stacks src = suffix ∧ e.stacks dst = List.replicate n true ∧
      (∀ i, i ≠ src → i ≠ dst → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 13 → i ≠ 14 → e.regs i = d.regs i) := by
  let a : Data := ⟨readRegs d.regs 13 14 none,StackRoutines.clearStacks dst d.stacks⟩
  have ha : Eval (.call (StackRoutines.clearProgram dst 13 14))
      (2*(d.stacks dst).length+3) d a :=
    .call _ (ListRegisterProgram.clear_run dst 13 14 d.regs d.stacks)
  have asrc : a.stacks src = radixWord n++suffix :=
    (StackRoutines.clearStacks_frame dst src d.stacks hne).trans hs
  have adst : a.stacks dst = [] := StackRoutines.clearStacks_src dst d.stacks
  let b := (StructuredProgram.Atom.pop src (13 : Fin 16) 14).eval a
  have hb : Eval (atom (.pop src 13 14)) 1 a b := .base (.atom _ _)
  have bv : b.regs 13 = decide (0<n) := by
    cases n <;> simp (config := {zetaDelta := true})
      [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
       execInstr,readRegs,asrc,radixWord,List.replicate_succ]
  have bp : b.regs 14 = true := by
    cases n <;> simp (config := {zetaDelta := true})
      [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
       execInstr,readRegs,asrc,radixWord,List.replicate_succ]
  have bs : b.stacks src = (radixWord n).tail++suffix := by
    cases n <;> simp (config := {zetaDelta := true})
      [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
       execInstr,asrc,radixWord,List.replicate_succ]
  have bf (i : Fin 15) (hi : i ≠ src) : b.stacks i = a.stacks i := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hi]
  obtain ⟨e,he,_,_,es,ed,ef⟩ := drain_eval digitPorts (by decide) src dst hne n suffix [] b
    bv bp bs ((bf dst hne.symm).trans adst)
  have h := ha.seq (hb.seq (he.seq (.base (.skip _))))
  rw [show 2*(d.stacks dst).length+3+(1+(3*n+1+0)) = 2*(d.stacks dst).length+3*n+5 by omega] at h
  refine ⟨e,h,es,by simpa using ed,?_,?_⟩
  · intro i hi hj
    exact (ef.2 i hi hj).trans ((bf i hi).trans (StackRoutines.clearStacks_frame dst i d.stacks hj))
  · intro i hi hj
    apply Eq.trans (ef.1 i hi hj)
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,hi,hj]

#print axioms readField_eval
#print axioms loadFlags_eval
#print axioms loadArchive_eval
#print axioms loadDigit_eval
end GIR.Complexity.ProducerLocalCheckLoop
