import GIR.Algebra.OwnershipPartition
import GIR.Algebra.CoefficientAlgebra

/-! Recovery across coefficient-equivalent representations of one polynomial.
The marked-reference and remote-expansion identities live in the counting layer. -/
namespace GIR.Counting

theorem ownership_atOne_congr {p q : Poly} (h : PolyEq p q) :
    atOne p = atOne q := by
  simpa [observe,atOne] using h (fun _ => 1)

/-- Every coefficient observation, including a single coefficient, is the
sum of the observations of the disjoint owner filters. -/
theorem degreeWindow_owner_observe_partition {w a cap lo : Nat} {p : Poly}
    (hp : DegreeWindow w a (w*cap) lo p) (hw : 0 < w) (weight : Exponent → Int) :
    ((List.range w).map fun i =>
      observe weight (p.filter fun (e,_) => owner cap e == some i)).sum = observe weight p :=
  owner_filter_weighted_sum cap w p (fun (e,c) => c * weight e) (fun t ht => by
    obtain ⟨i,hi,hil,_⟩ := degreeWindow_owner_exists hp hw t ht
    exact ⟨i,hi,hil⟩)

/-- Each axis may use a different representation, provided it is
coefficient-equivalent to the common reference. The degree bound is
required on only one representative; no assumption on the storage
normalization of the reference or the other representations is needed. -/
theorem common_reference_owner_recovery {w a cap lo : Nat} {p r : Poly}
    (hp : DegreeWindow w a (w*cap) lo p) (hw : 0 < w)
    (hpr : PolyEq p r) (q : Nat → Poly)
    (hq : ∀ i < w, PolyEq (q i) r) :
    ((List.range w).map fun i => ownedSum cap i (q i)).sum = atOne r := by
  calc
    _ = ((List.range w).map fun i => ownedSum cap i p).sum := by
      congr 1
      apply List.map_congr_left
      intro i hi
      exact ownedSum_congr _ _ (polyEq_trans (hq i (List.mem_range.mp hi)) (polyEq_symm hpr))
    _ = atOne p := degreeWindow_owner_filter_sum hp hw
    _ = atOne r := ownership_atOne_congr hpr

#print axioms ownership_atOne_congr
#print axioms degreeWindow_owner_observe_partition
#print axioms common_reference_owner_recovery
end GIR.Counting
