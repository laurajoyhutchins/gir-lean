import GIR.Complexity.Machine.LeafPreparationBudget
import GIR.Complexity.Machine.RawInputDFS
import GIR.Complexity.Machine.LeafRestore
import GIR.Complexity.Machine.LeafReduction
import GIR.Complexity.Asymptotics.LeafBudgetArithmetic

/-! Count the reduced physical formula, then restore unused-variable
multiplicity on the actual native leaf output port. The reduced-count
command remains the sole producer/consumer integration premise. -/
namespace GIR.Complexity.LeafMultiplicity
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSProgram SparseDFSRefinement DFSVisit
open GIR.SAT.Occurrence

/-- Explicit contract for the remaining producer/consumer worker:
execute on the actual reduced bytes in ports 95 and 66; retain marker
86 and persistent DFS ports; place the canonical reduced count on 263.
No cost oracle, host-side serializer or semantic instruction. -/
structure ReducedContract {n : Nat} (threshold : List Bool) (parameterBound : Nat)
    (producer : Code) (time space : Nat) : Prop where
  execution : ∀ (F : RawCNF n) (original d : Data),
    Valid 3 F → LeafReady 3 threshold parameterBound F original →
    SparsePriority.select (ExecCNF.formulaSet F) (BinaryArithmetic.toNat threshold) = none →
    Prepared F original d → (∀ i, (d.stacks i).length ≤ space) →
    ∃ t e, t ≤ time ∧ BoundedEval producer t d e space ∧
      e.stacks 263 = binaryNat (reducedCount F) ∧
      e.stacks 86 = d.stacks 86 ∧
      (∀ i, 256 ≤ i.val → i ≠ 263 → e.stacks i = d.stacks i)

def leaf (producer : Code) : Code := .seq prepare (.seq producer command)

/-- Once the actual reduced producer is supplied, the native DFS
LeafContract follows. The terminal resource premises apply to the
same physical input selected by the DFS, not a separate traversal. -/
theorem leaf_contract {n : Nat} (threshold : List Bool) (parameterBound : Nat)
    (producer : Code) (producerTime prepTime space : Nat)
    (hproducer : ReducedContract (n := n) threshold parameterBound producer producerTime space)
    (hroom : ∀ F : RawCNF n, Valid 3 F →
      SparsePriority.select (ExecCNF.formulaSet F) (BinaryArithmetic.toNat threshold) = none →
      LeafReduction.inputLength F+LeafReduction.allowance F ≤ space ∧
      LeafReduction.allowance F ≤ prepTime ∧
      8*n+(reduce n (source F)).n+20 ≤ space) :
    LeafContract (n := n) 3 threshold parameterBound (leaf producer)
      (prepTime+(2*space+3)*producerScratch.length+producerTime+
        3*(2*space+3)+13*n+27) space := by
  constructor
  intro F d hv hr ht hbound
  obtain ⟨hsize,hprep,hrestore⟩ := hroom F hv ht
  obtain ⟨tp,a,htp,hp,hpa⟩ := prepare_execution F d space
    hr.current hr.header hr.low_empty hbound hsize
  obtain ⟨tc,b,htc,hc,hcount,hm,hframe⟩ :=
    hproducer.execution F d a hv hr ht hpa hp.final_bound
  have hbheader : b.stacks 258 = Encoding.encodeNat n :=
    (hframe 258 (by decide) (by decide)).trans ((hpa.frame 258 (by decide)).trans hr.header)
  obtain ⟨tm,e,htm,he,hdone⟩ := execution F b space hv.width hbheader
    (hm.trans hpa.markers) hcount hc.final_bound hrestore
  have he' : BoundedEval command tm b e space := ⟨he.eval,he.space⟩
  have hp' : BoundedEval prepare tp d a space := ⟨hp.eval,hp.space⟩
  refine ⟨tp+(tc+tm),by omega,e,hp'.seq (hc.seq he'),?_⟩
  constructor
  · exact hdone.count
  · exact hdone.scratch
  · intro i hi
    have hhigh : 256 ≤ i.val := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne : i ≠ 263 := by intro h; subst i; simp at hi
    exact (hdone.persistent i hi).trans ((hframe i hhigh hne).trans (hpa.frame i hhigh))

theorem normalized_input_bound {n : Nat} (F : RawCNF n) (hv : Valid 3 F) :
    LeafReduction.inputLength F ≤ inputBudget n ∧ (reduce n (source F)).n ≤ inputBudget n :=
  normalized_input_bound_of_raw F hv.width hv.literal_nodup hv.clause_nodup

theorem leaf_contract_of_budget {n : Nat} (threshold : List Bool) (parameterBound : Nat)
    (producer : Code) (producerTime space : Nat)
    (hproducer : ReducedContract (n := n) threshold parameterBound producer producerTime space)
    (hspace : inputBudget n+preparationBudget n ≤ space) :
    LeafContract (n := n) 3 threshold parameterBound (leaf producer)
      (preparationBudget n+(2*space+3)*producerScratch.length+producerTime+
        3*(2*space+3)+13*n+27) space := by
  apply leaf_contract threshold parameterBound producer producerTime (preparationBudget n) space hproducer
  intro F hv _
  obtain ⟨hL,hm⟩ := normalized_input_bound F hv
  have hn : n ≤ inputBudget n := by unfold inputBudget; omega
  exact LeafBudgetArithmetic.preparation_room hn hL hm hspace

#print axioms normalized_input_bound
#print axioms leaf_contract_of_budget
#print axioms restored_count
#print axioms reduced_count_width
#print axioms execution
#print axioms prepare_execution
#print axioms leaf_contract
end GIR.Complexity.LeafMultiplicity
