import GIR.Algebra.DegreeSupport
import GIR.Algebra.Evaluation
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
theorem owner_filter_weighted_sum (cap u : Nat) (p : Poly) (f : Exponent × Int → Int)
    (h : ∀ t ∈ p, ∃ a, owner cap t.1 = some a ∧ a < u) :
    ((List.range u).map fun i => ((p.filter (fun (e,_) => owner cap e == some i)).map f).sum).sum = (p.map f).sum := by
  exact GIR.FiniteSums.sum_partition p (List.range u) (fun t => owner cap t.1) f
    List.nodup_range (fun t ht => by
      obtain ⟨a,ha,hu⟩ := h t ht
      exact ⟨a,List.mem_range.mpr hu,ha⟩)

/-- Exact signed recovery at all-ones evaluation. -/
theorem owner_filter_sum (cap u : Nat) (p : Poly)
    (h : ∀ t ∈ p, ∃ a, owner cap t.1 = some a ∧ a < u) :
    ((List.range u).map fun i => ((p.filter (fun (e,_) => owner cap e == some i)).map Prod.snd).sum).sum = atOne p :=
  owner_filter_weighted_sum cap u p Prod.snd h

/-- The admitted degree bound is enough for exhaustive ownership. -/
theorem degreeWindow_owner_filter_sum {w a cap lo : Nat} {p : Poly}
    (hp : DegreeWindow w a (w*cap) lo p) (hw : 0 < w) :
    ((List.range w).map fun i => ((p.filter (fun (e,_) => owner cap e == some i)).map Prod.snd).sum).sum = atOne p :=
  owner_filter_sum cap w p (fun t ht => by
    obtain ⟨i,hi,hil,_⟩ := degreeWindow_owner_exists hp hw t ht
    exact ⟨i,hi,hil⟩)

#print axioms owner_filters_disjoint
#print axioms owner_filter_weighted_sum
#print axioms owner_filter_sum
#print axioms degreeWindow_owner_filter_sum
end GIR.Counting
