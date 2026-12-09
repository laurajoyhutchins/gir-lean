import GIR.Complexity.Machine.RetrievalCandidateWorkspace
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames
import OAI.Algorithms.SubexponentialSAT.ProgramEncoding

/-! Physical candidate-record field decoding with exact stack and register frames. -/
namespace GIR.Complexity.RetrievalCandidateTraversal
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding

def field : RecordPrograms.Ports 42 48 where
  tag := 34
  present := 35
  found := 36
  source := 41
  payload := 42
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def unpack : Code :=
  .seq (.call (StackRoutines.transferProgram 45 41 34 35))
  (.seq (ProducerFieldLoader.readField field 6)
  (.seq (ProducerFieldLoader.readField field 31)
  (.seq (ProducerFieldLoader.readField field 47)
    (RecordPrograms.atom (.pop 41 34 35)))))

def fieldControl (a b : Data) : Prop :=
  ∀ i : Fin 42, i ≠ 34 → i ≠ 35 → i ≠ 36 → b.regs i = a.regs i

theorem fieldControl_trans {a b c : Data} (h : fieldControl a b) (h' : fieldControl b c) :
    fieldControl a c := fun i hi hj hk => (h' i hi hj hk).trans (h i hi hj hk)

theorem readField_exact (a : Data) (dst : Fin 48) (bits tail : List Bool)
    (h41 : a.stacks 41 = true::(Encoding.frame bits++tail)) (h42 : a.stacks 42 = [])
    (hd : a.stacks dst = []) (hd41 : dst ≠ 41) (hd42 : dst ≠ 42) :
    ∃ b, Eval (ProducerFieldLoader.readField field dst) (9*bits.length+8) a b ∧
      b.stacks = Function.update (Function.update a.stacks 41 tail) dst bits ∧
      fieldControl a b := by
  obtain ⟨b,hb,hs,hp,hd',hf,hr⟩ := ProducerFieldLoader.readField_eval_frame
    field dst hd41 hd42 a bits tail h41 h42 hd
  refine ⟨b,hb,?_,hr⟩
  funext i
  by_cases hi : i = dst
  · subst i; rw [Function.update_self]; exact hd'
  rw [Function.update_of_ne hi]
  by_cases hj : i = 41
  · subst i; rw [Function.update_self]; exact hs
  rw [Function.update_of_ne hj]
  by_cases hk : i = 42
  · subst i; exact hp.trans h42.symm
  exact hf i hj hk hi

theorem unpack_transfer (a : Data) (bits : List Bool) (h45 : a.stacks 45 = bits.reverse)
    (h41 : a.stacks 41 = []) :
    ∃ b, Eval (.call (StackRoutines.transferProgram 45 41 34 35)) (3*bits.length+3) a b ∧
      b.stacks = Function.update (Function.update a.stacks 45 []) 41 bits ∧ fieldControl a b := by
  let b : Data := ⟨readRegs a.regs 34 35 none,StackRoutines.transferStacks 45 41 a.stacks⟩
  have he := ListRegisterProgram.transfer_run (45 : Fin 48) 41 (34 : Fin 42) 35
    (by decide) (by decide) a.regs a.stacks
  rw [h45,List.length_reverse] at he
  refine ⟨b,.call _ he,?_,?_⟩
  · funext i
    by_cases hi : i = 41 <;> by_cases hj : i = 45 <;>
      simp [b,StackRoutines.transferStacks,hi,hj,h45,h41]
  · intro i hi hj _
    exact StackRoutines.readRegs_frame _ _ _ _ _ hi hj

theorem unpack_end (a : Data) (h41 : a.stacks 41 = [false]) :
    ∃ b, Eval (RecordPrograms.atom (.pop 41 34 35)) 1 a b ∧
      b.stacks = Function.update a.stacks 41 [] ∧ fieldControl a b := by
  let b := (StructuredProgram.Atom.pop (41 : Fin 48) (34 : Fin 42) 35).eval a
  refine ⟨b,.base (.atom _ _),?_,?_⟩
  · funext i
    by_cases hi : i = 41 <;> simp [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,h41,hi]
  · intro i hi hj _
    simp [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,h41,hi,hj]

def unpackedStacks (a : Data) (mask addr var : List Bool) : Fin 48 → List Bool :=
  fun i => if i = 6 then mask else if i = 31 then addr else if i = 47 then var
    else if i = 45 then [] else a.stacks i

/-- The record is consumed and its three actual fields are loaded in order.
The output is exact on every stack and preserves all non-parser registers. -/
theorem unpack_eval (a : Data) (mask addr var : List Bool)
    (h45 : a.stacks 45 = (encodeRecords [mask,addr,var]).reverse)
    (h41 : a.stacks 41 = []) (h42 : a.stacks 42 = [])
    (h6 : a.stacks 6 = []) (h31 : a.stacks 31 = []) (h47 : a.stacks 47 = []) :
    ∃ b, Eval unpack (3*(encodeRecords [mask,addr,var]).length+
      9*(mask.length+addr.length+var.length)+28) a b ∧
      b.stacks = unpackedStacks a mask addr var ∧ fieldControl a b := by
  obtain ⟨b1,he1,hs1,hr1⟩ := unpack_transfer a (encodeRecords [mask,addr,var]) h45 h41
  obtain ⟨b2,he2,hs2,hr2⟩ := readField_exact b1 6 mask (encodeRecords [addr,var])
    (by rw [hs1,Function.update_self]; rfl) (by simp [hs1,h42]) (by simp [hs1,h6]) (by decide) (by decide)
  obtain ⟨b3,he3,hs3,hr3⟩ := readField_exact b2 31 addr (encodeRecords [var])
    (by simp [hs2]; rfl) (by simp [hs2,hs1,h42]) (by simp [hs2,hs1,h31]) (by decide) (by decide)
  obtain ⟨b4,he4,hs4,hr4⟩ := readField_exact b3 47 var [false]
    (by simp [hs3]; rfl) (by simp [hs3,hs2,hs1,h42]) (by simp [hs3,hs2,hs1,h47]) (by decide) (by decide)
  obtain ⟨b5,he5,hs5,hr5⟩ := unpack_end b4 (by simp [hs4])
  refine ⟨b5,?_,?_,fieldControl_trans hr1 (fieldControl_trans hr2 (fieldControl_trans hr3 (fieldControl_trans hr4 hr5)))⟩
  · rw [show 3*(encodeRecords [mask,addr,var]).length+9*(mask.length+addr.length+var.length)+28 =
      (3*(encodeRecords [mask,addr,var]).length+3)+((9*mask.length+8)+((9*addr.length+8)+((9*var.length+8)+1))) by omega]
    exact he1.seq (he2.seq (he3.seq (he4.seq he5)))
  · funext i
    rw [hs5,hs4,hs3,hs2,hs1]
    simp only [Function.update_apply]
    unfold unpackedStacks
    by_cases h6' : i = 6 <;> by_cases h31' : i = 31 <;> by_cases h47' : i = 47 <;>
      by_cases h45' : i = 45 <;> by_cases h41' : i = 41 <;> simp_all

#print axioms readField_exact
#print axioms unpack_transfer
#print axioms unpack_end
#print axioms unpack_eval
end GIR.Complexity.RetrievalCandidateTraversal
