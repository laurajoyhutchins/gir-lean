import GIR.Complexity.Machine.RegisterDFSProjection
import GIR.Complexity.Machine.LeafPreparationBudget

/-! Actual complete leaf execution, independent of the outer DFS traversal.
Only the physical reduced-count producer remains a service premise. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open GIR.SAT.Occurrence
variable {R : Nat}

def occurrenceLeaf (hR : 80 ≤ R) (producer : Code R) : Code R :=
  .seq (lift hR LeafMultiplicity.prepare)
    (.seq producer (lift hR LeafMultiplicity.command))

def leafTime (n producerTime bound : Nat) : Nat :=
  LeafMultiplicity.preparationBudget n+(2*bound+3)*LeafMultiplicity.producerScratch.length+
    producerTime+3*(2*bound+3)+13*n+27+2

/-- A full terminal leaf run with measured preparation, native producer, and
restoration. All formula hypotheses concern the same input leaf. -/
theorem occurrenceLeaf_execution {n : Nat} (hR : 80 ≤ R)
    (producer : Code R) (producerTime space : Nat) (F : RawCNF n) (d : Data R)
    (hw : ∀ C ∈ F, C.length ≤ 3) (hl : ∀ C ∈ F, C.Nodup)
    (hc : (F.map ExecCNF.clauseSet).Nodup)
    (hbody : d.stacks 265 = SparseCountProgram.encodeBody F)
    (hheader : d.stacks 258 = Encoding.encodeNat n)
    (hlow : ∀ i, i.val < 256 → d.stacks i = [])
    (hbound : ∀ i, (d.stacks i).length ≤ space)
    (hproducer : ∀ a : Data R,
      LeafMultiplicity.Prepared F (project hR d) (project hR a) →
      (∀ i, (a.stacks i).length ≤ space) →
      ∃ t e, t ≤ producerTime ∧ BoundedEval producer t a e space ∧
        e.stacks 263 = binaryNat (LeafMultiplicity.reducedCount F) ∧
        e.stacks 86 = a.stacks 86 ∧
        (∀ i, 256 ≤ i.val → i ≠ 263 → e.stacks i = a.stacks i))
    (hspace : LeafMultiplicity.inputBudget n+LeafMultiplicity.preparationBudget n ≤ space) :
    ∃ t e, t ≤ leafTime n producerTime space ∧
      BoundedEval (occurrenceLeaf hR producer) t d e space ∧
      LeafMultiplicity.Restored F (project hR d) (project hR e) := by
  obtain ⟨hL,hm⟩ := LeafMultiplicity.normalized_input_bound_of_raw F hw hl hc
  have hn : n ≤ LeafMultiplicity.inputBudget n := by
    unfold LeafMultiplicity.inputBudget
    omega
  obtain ⟨hsize,hprep,hrestore⟩ := LeafBudgetArithmetic.preparation_room hn hL hm hspace
  change LeafReduction.allowance F ≤ LeafMultiplicity.preparationBudget n at hprep
  obtain ⟨tp,a0,htp,hp,hpa⟩ :=
    LeafMultiplicity.prepare_execution F (project hR d) space
      hbody hheader hlow hbound hsize
  let a := install hR d a0
  have hp' := lift_bounded_registers (regs hR) d a0 hp
  have hpa' : LeafMultiplicity.Prepared F (project hR d) (project hR a) := by
    simpa only [a,project_install] using hpa
  obtain ⟨tc,b,htc,hc,hcount,hmarkers,hframe⟩ :=
    hproducer a hpa' hp'.final_bound
  have haHeader : a.stacks 258 = d.stacks 258 :=
    (install_stack hR d a0 258).trans (hpa.frame 258 (by decide))
  have hbheader : b.stacks 258 = Encoding.encodeNat n :=
    (hframe 258 (by decide) (by decide)).trans (haHeader.trans hheader)
  have hbmarkers : b.stacks 86 =
      UnusedHeaderBoundary.markers n (LeafMultiplicity.source F)++[false] :=
    hmarkers.trans ((install_stack hR d a0 86).trans hpa.markers)
  obtain ⟨tm,e0,htm,he,hdone⟩ :=
    LeafMultiplicity.execution F (project hR b) space hw hbheader
      hbmarkers hcount hc.final_bound hrestore
  let e := install hR b e0
  have he' := lift_bounded_registers (regs hR) b e0 he
  refine ⟨tp+1+(tc+(tm+1)),e,?_,hp'.seq (hc.seq he'),?_⟩
  · unfold leafTime
    omega
  · change LeafMultiplicity.Restored F (project hR d) (project hR e)
    rw [show project hR e = e0 from project_install hR b e0]
    constructor
    · exact hdone.count
    · exact hdone.scratch
    · intro i hi
      have hhigh : 256 ≤ i.val := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne : i ≠ 263 := by intro h; subst i; simp at hi
      exact (hdone.persistent i hi).trans ((hframe i hhigh hne).trans
        ((install_stack hR d a0 i).trans (hpa.frame i hhigh)))
#print axioms occurrenceLeaf_execution
end GIR.Complexity.RegisterDFS
