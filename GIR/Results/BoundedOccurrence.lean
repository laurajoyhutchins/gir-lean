import GIR.CNF.Semantics
import GIR.SAT.OccurrenceBounds
import GIR.SAT.OccurrenceMultiplicity
import GIR.Geography.Embedding
import GIR.Counting.GeographicCount

/-! Composition of the occurrence reduction with the geographic counting engine. -/
namespace GIR.SAT.Occurrence
open GIR.Counting

/-- The geometric count receives the reduced formula, not the original
    formula. Multiply by the exact free-variable multiplicity. -/
def countWithOccurrenceReductionParameters (g k d cap n : Nat) (f : GIR.CNF.Formula) : Option Nat := do
  if !validInput n f then none else
  let r := reduce n f
  let c ← GIR.Counting.countGeographicWithParameters g k d cap r.n r.formula
  pure (2^r.unused*c)

/-- The incidence enumerator preserves all literal positions, in source order. -/
theorem edges_map_snd_eq (rows : List (List Nat)) :
    (GIR.Geography.edges rows).map Prod.snd = rows.flatten := by
  calc
    (GIR.Geography.edges rows).map Prod.snd = rows.zipIdx.flatMap Prod.fst := by
      simp [GIR.Geography.edges, List.map_flatMap, List.map_map, Function.comp_def]
    _ = (rows.zipIdx.map Prod.fst).flatten := by
      rw [List.flatten_eq_flatMap, List.flatMap_map]
      rfl
    _ = rows.flatten := by rw [List.zipIdx_map_fst]

/-- Valid input always passes the actual downstream bounded-degree graph
    admission test after occurrence reduction. -/
theorem reduce_validGraph (n : Nat) (f : GIR.CNF.Formula) (hv : validInput n f = true) :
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

/-- The exact reduction theorem also holds for the canonical finite
    model count. This does not assert correctness of the geographic counter. -/
theorem modelCount_eq_unusedFactor_mul_reducedModelCount (n : Nat) (f : GIR.CNF.Formula)
    (hv : validInput n f = true) :
    GIR.CNF.modelCount n f = 2^(reduce n f).unused *
      GIR.CNF.modelCount (reduce n f).n (reduce n f).formula :=
  models_length_eq_unusedFactor_mul_reducedLength n f hv

#print axioms edges_map_snd_eq
#print axioms reduce_validGraph
#print axioms modelCount_eq_unusedFactor_mul_reducedModelCount

#eval reduce 4 [[(0,true),(1,true)],[(0,false)]]
#eval countWithOccurrenceReductionParameters 2 1 0 2 4 [[(0,true),(1,true)],[(0,false)]]
#eval countWithOccurrenceReductionParameters 2 1 0 0 4 []

end GIR.SAT.Occurrence
