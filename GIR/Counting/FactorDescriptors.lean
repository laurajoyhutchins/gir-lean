import GIR.Complexity.Polynomial.ClusterStructuralCost

-- Semantic portion recovered from #242; no unary payload or physical archive.

/-! Ordered factor addresses, independent of assignment bits. Remote addresses
are occurrence indices in the selected incidence list, not deduplicated edges. -/
namespace GIR.Counting
open GIR.Scheme GIR.Algebra GIR.RobustRetrieval

abbrev FactorDescriptor := Sum Nat Nat

def factorDescriptors (s : Scheme I H) (axis color : Nat)
    (selected : List (I × Bool)) : List FactorDescriptor :=
  ((List.range s.predicates.length).filter fun i => s.predicates[i]![axis]! == color).map Sum.inl ++
  ((selected.zipIdx).filter fun z => z.1.2 && s.variables[(s.edge z.1.1).2]![axis]! == color).map
    (fun z => Sum.inr z.2)

/-- Invalid remote indices are refused rather than interpreted as a zero or unit. -/
def factorDescriptorValue (s : Scheme I H) (eta : H) (axis : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) : FactorDescriptor → Option Poly
  | .inl i => some (schemeClausePart s eta axis i selected x)
  | .inr j => selected[j]?.map (fun z => schemeLinearPart s eta axis true z.1 x)

/-- The descriptor list resolves to precisely the original factor occurrences
in their original order. No algebraic rearrangement or zero filtering. -/
theorem factorDescriptors_values (s : Scheme I H) (eta : H) (axis color : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) :
    (factorDescriptors s axis color selected).map (factorDescriptorValue s eta axis selected x) =
      (((List.range s.predicates.length).filter fun i => s.predicates[i]![axis]! == color).map
        (fun i => schemeClausePart s eta axis i selected x) ++
      (selected.filter fun z => z.2 && s.variables[(s.edge z.1).2]![axis]! == color).map
        (fun z => schemeLinearPart s eta axis true z.1 x)).map some := by
  let ok := fun z : I × Bool => z.2 && s.variables[(s.edge z.1).2]![axis]! == color
  unfold factorDescriptors
  rw [List.map_append,List.map_append]
  congr 1
  · simp [List.map_map,Function.comp_def,factorDescriptorValue]
  · change (((selected.zipIdx).filter (ok ∘ Prod.fst)).map (fun z => Sum.inr z.2)).map
      (factorDescriptorValue s eta axis selected x) = ((selected.filter ok).map
        (fun z => schemeLinearPart s eta axis true z.1 x)).map some
    rw [List.map_map,List.map_map]
    have hfilter : selected.filter ok = ((selected.zipIdx).filter (ok ∘ Prod.fst)).map Prod.fst := by
      exact (congrArg (List.filter ok) (List.zipIdx_map_fst 0 selected)).symm.trans List.filter_map
    rw [hfilter,List.map_map]
    apply List.map_congr_left
    intro z hz
    obtain ⟨v,j⟩ := z
    have hm := List.mem_zipIdx (List.mem_filter.mp hz).1
    have hj : j < selected.length := by omega
    have hv : selected[j]? = some v := by
      rw [List.getElem?_eq_getElem hj]
      congr 1
      simpa using hm.2.2.symm
    simp [Function.comp_def,factorDescriptorValue,hv]

theorem factorDescriptors_length_le (s : Scheme I H) (axis color : Nat)
    (selected : List (I × Bool)) :
    (factorDescriptors s axis color selected).length ≤ s.predicates.length + selected.length := by
  unfold factorDescriptors
  simp only [List.length_append,List.length_map]
  have h₁ := List.length_filter_le (fun i => s.predicates[i]![axis]! == color) (List.range s.predicates.length)
  have h₂ := List.length_filter_le (fun z : (I × Bool) × Nat =>
    z.1.2 && s.variables[(s.edge z.1.1).2]![axis]! == color) selected.zipIdx
  rw [List.length_range] at h₁
  rw [List.length_zipIdx] at h₂
  exact Nat.add_le_add h₁ h₂


/-- Connect the recovered descriptors to the already-existing actual factor list.
No second polynomial implementation is introduced. -/
theorem factorDescriptors_clusterFactors (s : Scheme I H) (eta : H) (axis color : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) :
    (factorDescriptors s axis color selected).map (factorDescriptorValue s eta axis selected x) =
      (GIR.Complexity.clusterFactors s eta axis color selected x).map some := by
  simpa only [GIR.Complexity.clusterFactors] using
    factorDescriptors_values s eta axis color selected x

#print axioms factorDescriptors_values
#print axioms factorDescriptors_length_le
#print axioms factorDescriptors_clusterFactors
end GIR.Counting
