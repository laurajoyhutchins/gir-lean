import GIR.Complexity.Machine.RetrievalCandidateArchive
import GIR.Complexity.Machine.RetrievalCandidateUnpack
import GIR.Complexity.Machine.RetrievalCandidateAssignment

/-! Compose actual reset, archive replay, record decoding, and assignment
lookup. The endpoint is a fully specified physical producer input. -/
namespace GIR.Complexity.RetrievalCandidateTraversal
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding

def prepareRecord : Code := .seq reset (.seq restore (.seq unpack assignmentLookup))

def preparationCost (a : Data) (mask addr : List Bool) (i : Nat) : Nat :=
  2*workBits a+125+archiveCost a+3*(encodeRecords [mask,addr,List.replicate i true]).length+
    9*(mask.length+addr.length+i)+28+4*i+12+2*((a.stacks 40).drop (i+1)).length

def preparedStacks (a : Data) (mask addr : List Bool) : Fin 48 → List Bool :=
  fun j => match j.val with
    | 5 => a.stacks 36
    | 6 => mask
    | 15 => a.stacks 37
    | 30 => a.stacks 38
    | 31 => addr
    | 32 => a.stacks 39
    | 24 | 36 | 37 | 38 | 39 | 40 | 44 => a.stacks j
    | _ => []

/-- Preparation leaves no arbitrary input words on the producer ports.
All remaining input records and the accumulator are preserved. -/
theorem prepareRecord_eval (a : Data) (mask addr : List Bool) (i : Nat)
    (hi : i < (a.stacks 40).length) (htmp : a.stacks 43 = [])
    (hpacket : a.stacks 45 = (encodeRecords [mask,addr,List.replicate i true]).reverse) :
    ∃ n b, Eval prepareRecord n a b ∧ n ≤ preparationCost a mask addr i ∧
      b.stacks = preparedStacks a mask addr ∧ b.regs 33 = (a.stacks 40)[i]! ∧
      (∀ j ∈ resetRegs, b.regs j = false) ∧ b.regs 32 = a.regs 32 ∧
      (∀ j : Fin 42, 37 ≤ j.val → j.val ≤ 39 → b.regs j = a.regs j) := by
  obtain ⟨n,c,hc,hn,hcs,hcr,hcf⟩ := reset_eval a
  have hcTmp : c.stacks 43 = [] := by rw [hcs]; simpa [workPorts] using htmp
  obtain ⟨d,hd,hds,hdr⟩ := restore_eval c hcTmp
    (by rw [hcs]; simp [workPorts]) (by rw [hcs]; simp [workPorts])
    (by rw [hcs]; simp [workPorts]) (by rw [hcs]; simp [workPorts]) (by rw [hcs]; simp [workPorts])
  have hcCost : archiveCost c = archiveCost a := by
    unfold archiveCost
    simp [hcs,workPorts]
  have hpacket' : d.stacks 45 = (encodeRecords [mask,addr,List.replicate i true]).reverse := by
    rw [hds]; simpa [restoredStacks,hcs,workPorts] using hpacket
  obtain ⟨e,he,hes,her⟩ := unpack_eval d mask addr (List.replicate i true) hpacket'
    (by rw [hds]; simp [restoredStacks,hcs,workPorts])
    (by rw [hds]; simp [restoredStacks,hcs,workPorts])
    (by rw [hds]; simp [restoredStacks,hcs,workPorts])
    (by rw [hds]; simp [restoredStacks,hcs,workPorts])
    (by rw [hds]; simp [restoredStacks,hcs,workPorts])
  have he47 : e.stacks 47 = List.replicate i true := by rw [hes]; rfl
  have he46 : e.stacks 46 = a.stacks 40 := by
    rw [hes]; simp [unpackedStacks,hds,restoredStacks,hcs,workPorts]
  obtain ⟨b,hb,hbit,h47,h46,hbs,hbr⟩ := assignmentLookup_eval e i (a.stacks 40) hi he47 he46
  have hkeep (j : Fin 42) (hj : j ≠ 34) (hk : j ≠ 35) (hl : j ≠ 36)
      (hm : ¬ ∃ k, assignmentRegs k = j) : b.regs j = c.regs j := by
    exact (hbr j hm).trans ((her j hj hk hl).trans (hdr j hj hk))
  refine ⟨n+(archiveCost c+((3*(encodeRecords [mask,addr,List.replicate i true]).length+
      9*(mask.length+addr.length+(List.replicate i true).length)+28)+
      (4*i+12+2*((a.stacks 40).drop (i+1)).length))),b,hc.seq (hd.seq (he.seq hb)),?_,?_,hbit,?_,?_,?_⟩
  · unfold preparationCost
    rw [hcCost,List.length_replicate]
    omega
  · funext j
    by_cases h46' : j = 46
    · subst j; exact h46
    by_cases h47' : j = 47
    · subst j; exact h47
    rw [hbs j h46' h47',hes]
    unfold unpackedStacks
    rw [hds]
    fin_cases j <;> first | contradiction | simp [restoredStacks,preparedStacks,hcs,workPorts,htmp]
  · intro j hj
    have hv : 8 ≤ j.val ∧ j.val ≤ 15 := by
      have h : ∀ k ∈ resetRegs, 8 ≤ (k : Fin 42).val ∧ k.val ≤ 15 := by decide
      exact h j hj
    have h34 : j ≠ 34 := by intro h; subst j; omega
    have h35 : j ≠ 35 := by intro h; subst j; omega
    have h36 : j ≠ 36 := by intro h; subst j; omega
    have hm : ¬ ∃ k, assignmentRegs k = j := by
      rintro ⟨k,hk⟩
      have h : 33 ≤ (assignmentRegs k).val := by fin_cases k <;> decide
      rw [hk] at h; omega
    exact (hkeep j h34 h35 h36 hm).trans (hcr j hj)
  · exact (hkeep 32 (by decide) (by decide) (by decide) (by decide)).trans
      (hcf 32 (by decide) (by decide) (by decide))
  · intro j hj hk
    have h34 : j ≠ 34 := by intro h; subst j; omega
    have h35 : j ≠ 35 := by intro h; subst j; omega
    have h36 : j ≠ 36 := by intro h; subst j; omega
    have hm : ¬ ∃ k, assignmentRegs k = j := by
      rintro ⟨k,hk'⟩
      have h : (assignmentRegs k).val ≤ 36 ∨ 40 ≤ (assignmentRegs k).val := by fin_cases k <;> decide
      rw [hk'] at h; omega
    have hnot : j ∉ resetRegs := by
      intro h
      have hv : ∀ k ∈ resetRegs, (k : Fin 42).val ≤ 15 := by decide
      have h' := hv j h; omega
    exact (hkeep j h34 h35 h36 hm).trans (hcf j hnot h34 h35)

#print axioms prepareRecord_eval
end GIR.Complexity.RetrievalCandidateTraversal
