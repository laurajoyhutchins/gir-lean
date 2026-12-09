import GIR.Complexity.Machine.RetrievalFactorFold

/-! Fixed, physical field loading and reusable workspace cleanup.
A field is read by the existing finite framed parser, then transferred
from its reversed scratch to the destination. Every command argument
here is a static port choice, never data-dependent generated code. -/
namespace GIR.Complexity.ProducerFieldLoader
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding

def clearMany {r s : Nat} (value present : Fin r) : List (Fin s) → Cmd r s
  | [] => .base .skip
  | i::is => .seq (.call (StackRoutines.clearProgram i value present)) (clearMany value present is)

def clearManyStacks {s : Nat} (is : List (Fin s)) (words : Fin s → List Bool) :
    Fin s → List Bool := is.foldl (fun w i => StackRoutines.clearStacks i w) words

theorem clearManyStacks_apply {s : Nat} (is : List (Fin s))
    (words : Fin s → List Bool) (j : Fin s) :
    clearManyStacks is words j = if j ∈ is then [] else words j := by
  induction is generalizing words with
  | nil => rfl
  | cons i is ih =>
    change clearManyStacks is (StackRoutines.clearStacks i words) j = _
    rw [ih]
    by_cases h : j ∈ is
    · simp [h]
    · by_cases hj : j = i <;> simp [h,hj,StackRoutines.clearStacks]

theorem clearMany_eval {r s : Nat} (value present : Fin r)
    (is : List (Fin s)) (a : State r s) :
    ∃ n b, Eval (clearMany value present is) n a b ∧
      n ≤ (is.map (fun i => 2*(a.stacks i).length+3)).sum ∧
      b.stacks = clearManyStacks is a.stacks ∧
      (∀ j : Fin r, j ≠ value → j ≠ present → b.regs j = a.regs j) := by
  induction is generalizing a with
  | nil =>
    exact ⟨0,a,.base (.skip _),by simp,rfl,by intros; rfl⟩
  | cons i is ih =>
    let c : State r s := ⟨readRegs a.regs value present none,
      StackRoutines.clearStacks i a.stacks⟩
    have hc : Eval (.call (StackRoutines.clearProgram i value present))
        (2*(a.stacks i).length+3) a c :=
      .call _ (ListRegisterProgram.clear_run i value present a.regs a.stacks)
    obtain ⟨n,b,hb,hn,hs,hr⟩ := ih c
    have hlen (j : Fin s) : (c.stacks j).length ≤ (a.stacks j).length := by
      by_cases h : j = i <;> simp [c,StackRoutines.clearStacks,h]
    have hsum : (is.map (fun j => 2*(c.stacks j).length+3)).sum ≤
        (is.map (fun j => 2*(a.stacks j).length+3)).sum := by
      induction is with
      | nil => simp
      | cons j js ih' =>
        simp only [List.map_cons,List.sum_cons]
        have hj := hlen j
        omega
    refine ⟨_,b,hc.seq hb,?_,hs,?_⟩
    · simp only [List.map_cons,List.sum_cons]
      omega
    · intro j hv hp
      exact (hr j hv hp).trans (StackRoutines.readRegs_frame _ _ _ _ _ hv hp)

def readField {r s : Nat} (p : RecordPrograms.Ports r s) (dst : Fin s) : Cmd r s :=
  .seq (RecordPrograms.atom (.pop p.source p.tag p.present))
    (.seq (RecordPrograms.reader p)
      (.call (StackRoutines.transferProgram p.payload dst p.tag p.present)))

/-- One actual field load. The destination is empty, the rest of the
record cursor and every unrelated physical stack are retained. -/
theorem readField_eval {r s : Nat} (p : RecordPrograms.Ports r s) (dst : Fin s)
    (hdsrc : dst ≠ p.source) (hdpayload : dst ≠ p.payload)
    (a : State r s) (bits tail : List Bool)
    (hs : a.stacks p.source = true::(Encoding.frame bits++tail))
    (hp : a.stacks p.payload = []) (hd : a.stacks dst = []) :
    ∃ b, Eval (readField p dst) (9*bits.length+8) a b ∧
      b.stacks p.source = tail ∧ b.stacks p.payload = [] ∧ b.stacks dst = bits ∧
      (∀ i : Fin s, i ≠ p.source → i ≠ p.payload → i ≠ dst → b.stacks i = a.stacks i) := by
  let v := a.regs p.tag
  let pr := a.regs p.present
  let f := a.regs p.found
  have hself := RecordPrograms.state_eq_self p a v pr f
    (true::(Encoding.frame bits++tail)) [] rfl rfl rfl hs hp
  have hpop := RecordPrograms.pop_eval p a v pr f true (Encoding.frame bits++tail) []
  rw [hself] at hpop
  have hread := RecordPrograms.reader_eval p a bits tail [] true true f
  rw [List.append_nil] at hread
  let c := RecordPrograms.state p a false true f tail bits.reverse
  have hcd : c.stacks dst = [] :=
    (RecordPrograms.state_stack_frame p a _ _ _ _ _ dst hdsrc hdpayload).trans hd
  have hcp : c.stacks p.payload = bits.reverse := RecordPrograms.state_payload p a _ _ _ _ _
  let b : State r s := ⟨readRegs c.regs p.tag p.present none,
    StackRoutines.transferStacks p.payload dst c.stacks⟩
  have h := ListRegisterProgram.transfer_run p.payload dst p.tag p.present
    (Ne.symm hdpayload) p.tag_ne_present c.regs c.stacks
  rw [hcp,List.length_reverse] at h
  have hb : Eval (.call (StackRoutines.transferProgram p.payload dst p.tag p.present))
      (3*bits.length+3) c b := .call _ h
  refine ⟨b,?_,?_,?_,?_,?_⟩
  · rw [show 9*bits.length+8 = 1+((6*bits.length+4)+(3*bits.length+3)) by omega]
    exact hpop.seq (hread.seq hb)
  · exact (StackRoutines.transferStacks_frame p.payload dst p.source c.stacks
      p.source_ne_payload (Ne.symm hdsrc)).trans (RecordPrograms.state_source p a _ _ _ _ _)
  · exact StackRoutines.transferStacks_src p.payload dst c.stacks (Ne.symm hdpayload)
  · change (StackRoutines.transferStacks p.payload dst c.stacks) dst = bits
    rw [StackRoutines.transferStacks_dst,hcp,hcd,List.reverse_reverse,List.append_nil]
  · intro i hi hj hk
    exact (StackRoutines.transferStacks_frame p.payload dst i c.stacks hj hk).trans
      (RecordPrograms.state_stack_frame p a _ _ _ _ _ i hi hj)

#print axioms clearManyStacks_apply
#print axioms clearMany_eval
#print axioms readField_eval
end GIR.Complexity.ProducerFieldLoader
