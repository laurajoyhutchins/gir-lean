import GIR.Geography.PreparedSupport

namespace GIR.Complexity
open GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

/-- Physical decoder term count cannot exceed the occupied copy, even
when no terms survive cancellation. Every stored incidence has its actual
allocation mask. -/
theorem placedIncidence_sizes (g k n d : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (i : Incidence)
    (hi : i ∈ (prepare (place g k n (f.map (List.map Prod.fst))) d f).incidences) :
    i.mask.length = 2*k ∧ i.terms.length ≤ databaseSizeRun k := by
  let rows := f.map (List.map Prod.fst)
  let q := place g k n rows
  change i ∈ (prepare q d f).incidences at hi
  unfold prepare at hi
  obtain ⟨⟨c,j⟩,hc,hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hi
  have hj := List.mem_zipIdx hc
  simp at hj
  have hcopy : c ∈ copies q := by
    rw [hj.2]
    exact List.getElem_mem hj.1
  have hs' : s ∈ q.slots := by
    have hh := hcopy
    unfold copies at hh
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hh
    exact (List.mem_filter.mp hs).1
  exact ⟨((mem_addresses k s.mask).mp (place_mask_mem g k n rows s hs')).1,
    Nat.le_trans (List.length_filterMap_le _ _) (place_copy_capacity g k n rows hg hv c hcopy)⟩

#print axioms placedIncidence_sizes
end GIR.Complexity
