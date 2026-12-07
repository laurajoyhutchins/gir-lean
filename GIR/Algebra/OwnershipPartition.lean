import GIR.Algebra.DegreeBounds
import GIR.Algebra.Evaluation
import GIR.Algebra.CoefficientAlgebra
import GIR.Foundations.FiniteSums

/-! Exact partition of a signed sparse polynomial by its executable owner.
The result counts list occurrences, including repeated keys and negative coefficients. -/
namespace GIR.Counting

/-- A stored occurrence cannot appear in two distinct owner filters. -/
theorem owner_filters_disjoint (cap i j : Nat) (p : Poly) (hij : i ≠ j) :
    ∀ t ∈ p.filter (fun (e,_) => owner cap e == some i),
      t ∉ p.filter (fun (e,_) => owner cap e == some j) := by
  intro t hi hj
  have he : owner cap t.1 = some i := beq_iff_eq.mp (List.mem_filter.mp hi).2
  have hf : owner cap t.1 = some j := beq_iff_eq.mp (List.mem_filter.mp hj).2
  exact hij (Option.some.inj (he.symm.trans hf))

/-- Every integer-weighted observation partitions exactly, with no
normalization or cancellation assumptions. The weights may depend on the
whole stored occurrence. -/
theorem sum_ownerFilters_eq_weightedSum (cap u : Nat) (p : Poly) (f : Exponent × Int → Int)
    (h : ∀ t ∈ p, ∃ a, owner cap t.1 = some a ∧ a < u) :
    ((List.range u).map fun i => ((p.filter (fun (e,_) => owner cap e == some i)).map f).sum).sum = (p.map f).sum := by
  exact GIR.FiniteSums.sum_partition p (List.range u) (fun t => owner cap t.1) f
    List.nodup_range (fun t ht => by
      obtain ⟨a,ha,hu⟩ := h t ht
      exact ⟨a,List.mem_range.mpr hu,ha⟩)

/-- Exact signed recovery at all-ones evaluation. -/
theorem sum_ownerFilters_eq_atOne (cap u : Nat) (p : Poly)
    (h : ∀ t ∈ p, ∃ a, owner cap t.1 = some a ∧ a < u) :
    ((List.range u).map fun i => ((p.filter (fun (e,_) => owner cap e == some i)).map Prod.snd).sum).sum = atOne p :=
  sum_ownerFilters_eq_weightedSum cap u p Prod.snd h

/-- The admitted degree bound is enough for exhaustive ownership. -/
theorem sum_ownedCoefficients_eq_atOne_of_degreeBounds {w a cap lo : Nat} {p : Poly}
    (hp : DegreeBounds w a (w*cap) lo p) (hw : 0 < w) :
    ((List.range w).map fun i => ((p.filter (fun (e,_) => owner cap e == some i)).map Prod.snd).sum).sum = atOne p :=
  sum_ownerFilters_eq_atOne cap w p (fun t ht => by
    obtain ⟨i,hi,hil,_⟩ := degreeBounds_owner_exists hp hw t ht
    exact ⟨i,hi,hil⟩)

#print axioms owner_filters_disjoint
#print axioms sum_ownerFilters_eq_weightedSum
#print axioms sum_ownerFilters_eq_atOne
#print axioms sum_ownedCoefficients_eq_atOne_of_degreeBounds

/-! Compatibility names for active dependent milestones. Use canonical names in new proofs. -/
abbrev owner_filter_weighted_sum := @sum_ownerFilters_eq_weightedSum
abbrev owner_filter_sum := @sum_ownerFilters_eq_atOne
abbrev degreeWindow_owner_filter_sum := @sum_ownedCoefficients_eq_atOne_of_degreeBounds

/-! Recovery across coefficient-equivalent representations of a common polynomial. -/

theorem atOne_congr_of_polyEq {p q : Poly} (h : PolyEq p q) :
    atOne p = atOne q := by
  simpa [observe,atOne] using h (fun _ => 1)

/-- Every coefficient observation, including a single coefficient, is the
sum of the observations of the disjoint owner filters. -/
theorem sum_ownerFilterObservations_eq_observe {w a cap lo : Nat} {p : Poly}
    (hp : DegreeBounds w a (w*cap) lo p) (hw : 0 < w) (weight : Exponent → Int) :
    ((List.range w).map fun i =>
      observe weight (p.filter fun (e,_) => owner cap e == some i)).sum = observe weight p :=
  sum_ownerFilters_eq_weightedSum cap w p (fun (e,c) => c * weight e) (fun t ht => by
    obtain ⟨i,hi,hil,_⟩ := degreeBounds_owner_exists hp hw t ht
    exact ⟨i,hi,hil⟩)

/-- Each axis may use a different representation, provided it is
coefficient-equivalent to the common reference. The degree bound is
required on only one representative; no assumption on the storage
normalization of the reference or the other representations is needed. -/
theorem sum_ownedSum_eq_atOne_of_polyEq {w a cap lo : Nat} {p r : Poly}
    (hp : DegreeBounds w a (w*cap) lo p) (hw : 0 < w)
    (hpr : PolyEq p r) (q : Nat → Poly)
    (hq : ∀ i < w, PolyEq (q i) r) :
    ((List.range w).map fun i => ownedSum cap i (q i)).sum = atOne r := by
  calc
    _ = ((List.range w).map fun i => ownedSum cap i p).sum := by
      congr 1
      apply List.map_congr_left
      intro i hi
      exact ownedSum_congr _ _ (polyEq_trans (hq i (List.mem_range.mp hi)) (polyEq_symm hpr))
    _ = atOne p := sum_ownedCoefficients_eq_atOne_of_degreeBounds hp hw
    _ = atOne r := atOne_congr_of_polyEq hpr

#print axioms atOne_congr_of_polyEq
#print axioms sum_ownerFilterObservations_eq_observe
#print axioms sum_ownedSum_eq_atOne_of_polyEq

/-! Compatibility names for active dependent milestones. Use canonical names in new proofs. -/
abbrev ownership_atOne_congr := @atOne_congr_of_polyEq
abbrev degreeWindow_owner_observe_partition := @sum_ownerFilterObservations_eq_observe
abbrev common_reference_owner_recovery := @sum_ownedSum_eq_atOne_of_polyEq

end GIR.Counting
