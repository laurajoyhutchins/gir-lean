import GIR.Complexity.Machine.RegisterDFSRaw
import GIR.Complexity.Machine.LeafMultiplicity

/-! Native wide producer/consumer contract between the charged reducer
and multiplicity restoration. Both existing preparation and restoration
are relocated as actual calls; the producer uses all R registers. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSRefinement
open GIR.SAT.Occurrence

variable {R : Nat}

structure ReducedContract {n : Nat} (hR : 80 ≤ R) (threshold : List Bool) (parameterBound : Nat)
    (producer : Code R) (time space : Nat) : Prop where
  execution : ∀ (F : RawCNF n) (original d : Data R),
    Valid 3 F → LeafReady hR 3 threshold parameterBound F original →
    SparsePriority.select (ExecCNF.formulaSet F) (BinaryArithmetic.toNat threshold) = none →
    LeafMultiplicity.Prepared F (project hR original) (project hR d) → (∀ i, (d.stacks i).length ≤ space) →
    ∃ t e, t ≤ time ∧ BoundedEval producer t d e space ∧
      e.stacks 263 = binaryNat (LeafMultiplicity.reducedCount F) ∧
      e.stacks 86 = d.stacks 86 ∧
      (∀ i, 256 ≤ i.val → i ≠ 263 → e.stacks i = d.stacks i)


def occurrenceLeaf (hR : 80 ≤ R) (producer : Code R) : Code R :=
  .seq (lift hR LeafMultiplicity.prepare)
    (.seq producer (lift hR LeafMultiplicity.command))

def leafTime (n producerTime bound : Nat) : Nat :=
  LeafMultiplicity.preparationBudget n+(2*bound+3)*LeafMultiplicity.producerScratch.length+
    producerTime+3*(2*bound+3)+13*n+27+2

/-- Only the concrete wide producer remains a leaf implementation
premise. No 80-register implementation of it is assumed. -/
theorem occurrence_leaf_contract {n : Nat} (hR : 80 ≤ R)
    (threshold : List Bool) (parameterBound : Nat)
    (producer : Code R) (producerTime space : Nat)
    (hproducer : ReducedContract (n := n) hR threshold parameterBound producer producerTime space)
    (hspace : LeafMultiplicity.inputBudget n+LeafMultiplicity.preparationBudget n ≤ space) :
    LeafContract (n := n) hR 3 threshold parameterBound (occurrenceLeaf hR producer)
      (leafTime n producerTime space) space := by
  constructor
  intro F d hv hr ht hbound
  obtain ⟨hL,hm⟩ := LeafMultiplicity.normalized_input_bound F hv
  have hn : n ≤ LeafMultiplicity.inputBudget n := by
    unfold LeafMultiplicity.inputBudget
    omega
  obtain ⟨hsize,hprep,hrestore⟩ := LeafBudgetArithmetic.preparation_room hn hL hm hspace
  obtain ⟨tp,a0,htp,hp,hpa⟩ :=
    LeafMultiplicity.prepare_execution F (project hR d) space
      hr.current hr.header hr.low_empty hbound hsize
  let a := install hR d a0
  have hp' := lift_bounded hR d a0 hp hbound
  have hpa' : LeafMultiplicity.Prepared F (project hR d) (project hR a) := by
    simpa only [a,project_install] using hpa
  obtain ⟨tc,b,htc,hc,hcount,hmarkers,hframe⟩ :=
    hproducer.execution F d a hv hr ht hpa' hp'.final_bound
  have haHeader : a.stacks 258 = d.stacks 258 :=
    (install_stack hR d a0 258).trans (hpa.frame 258 (by decide))
  have hbheader : b.stacks 258 = Encoding.encodeNat n :=
    (hframe 258 (by decide) (by decide)).trans (haHeader.trans hr.header)
  have hbmarkers : b.stacks 86 =
      UnusedHeaderBoundary.markers n (LeafMultiplicity.source F)++[false] :=
    hmarkers.trans ((install_stack hR d a0 86).trans hpa.markers)
  obtain ⟨tm,e0,htm,he,hdone⟩ :=
    LeafMultiplicity.execution F (project hR b) space hv.width hbheader
      hbmarkers hcount hc.final_bound hrestore
  let e := install hR b e0
  have he' := lift_bounded hR b e0 ⟨he.eval,he.space⟩ hc.final_bound
  refine ⟨tp+1+(tc+(tm+1)),?_,e,hp'.seq (hc.seq he'),?_⟩
  · unfold leafTime
    omega
  · change DFSVisit.LeafDone F (project hR d) (project hR e)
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

#print axioms occurrence_leaf_contract
end GIR.Complexity.RegisterDFS
