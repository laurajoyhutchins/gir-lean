import GIR.Complexity.Composition.PolyTLeafCompiler
import GIR.Complexity.Composition.PolyTLeafResources
import GIR.Complexity.Composition.PolyTAssignmentCompiler
import GIR.SAT.OccurrenceBounds

/-! Install the already certified concrete prepared counter in the actual leaf.
The remaining resource premise is numerical; no callback is left abstract. -/
namespace GIR.Complexity.PolyTLeafRun
open Groundwork GIR.SAT.Occurrence

abbrev preparedCounter := PolyTDenseTraversal.body PolyTContractionRun.machine
abbrev geographicLeaf := machine preparedCounter

@[instance_reducible] noncomputable def geographicLeafCompiler : IsPolyT geographicLeaf := by
  letI := PolyTAssignmentFactors.preparedCounterCompiler
  exact leafIsPolyT preparedCounter

theorem edges_map_snd_eq (rows : List (List Nat)) :
    (GIR.Geography.edges rows).map Prod.snd = rows.flatten := by
  calc
    (GIR.Geography.edges rows).map Prod.snd = rows.zipIdx.flatMap Prod.fst := by
      simp [GIR.Geography.edges, List.map_flatMap, List.map_map, Function.comp_def]
    _ = (rows.zipIdx.map Prod.fst).flatten := by
      rw [List.flatten_eq_flatMap, List.flatMap_map]
      rfl
    _ = rows.flatten := by rw [List.zipIdx_map_fst]

/-- The occurrence reduction always admits the actual degree-three graph. -/
theorem reduced_validGraph (n : Nat) (f : GIR.CNF.Formula) (hv : validInput n f = true) :
    GIR.Geography.validGraph (reduce n f).n ((reduce n f).formula.map (List.map Prod.fst)) = true := by
  unfold GIR.Geography.validGraph
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro row hr
    obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true]
    exact ⟨⟨reduce_width_le n f hv r hrow, reduce_rows_nodup n f r hrow⟩,
      reduce_rows_in_range n f r hrow⟩
  · apply List.all_eq_true.mpr
    intro j _
    apply decide_eq_true_eq.mpr
    have he : (GIR.Geography.edges ((reduce n f).formula.map (List.map Prod.fst))).countP
        (fun e => e.2 == j) = occurrenceDegree (reduce n f).formula j := by
      rw [occurrenceDegree, occurrenceIds, List.count_eq_countP, List.map_flatten,
        ← edges_map_snd_eq, List.countP_map]
      rfl
    rw [he]
    exact reduce_degree_le n f j

#print axioms geographicLeafCompiler
#print axioms reduced_validGraph
end GIR.Complexity.PolyTLeafRun
