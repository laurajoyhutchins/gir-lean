import GIR.Complexity.Machine.RegisterDFSLeafExecution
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
  obtain ⟨t,e,htime,he,hdone⟩ := occurrenceLeaf_execution hR producer producerTime space F d
    hv.width hv.literal_nodup hv.clause_nodup hr.current hr.header hr.low_empty hbound
    (fun a ha hb => hproducer.execution F d a hv hr ht ha hb) hspace
  exact ⟨t,htime,e,he,⟨hdone.count,hdone.scratch,hdone.persistent⟩⟩

#print axioms occurrence_leaf_contract
end GIR.Complexity.RegisterDFS
