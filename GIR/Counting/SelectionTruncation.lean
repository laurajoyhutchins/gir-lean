import GIR.Counting.DegreeAccounting
import GIR.Counting.MaskEnumeration

open GIR.Scheme

open GIR.Algebra

/-! Replace the full selection sum by the actual bounded streaming fold. -/
namespace GIR.Counting
open GIR.RobustRetrieval

private theorem sum_filter_of_zero (xs : List α) (p : α → Bool) (f : α → Int)
    (h : ∀ x ∈ xs, p x = false → f x = 0) :
    ((xs.filter p).map f).sum = (xs.map f).sum := by
  rw [GIR.FiniteSums.sum_filter_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  cases hp : p x <;> simp [hp,h x hx]

/-- The actual loop sums all full-width selections exactly, because every
omitted term is zero before any cross-selection cancellation. -/
theorem foldMasks_schemeContract_eq_fullSum (s : Scheme I H) (h : SchemeValid s n cap f)
    (eta gamma : H) (axis : Nat) (ha : axis < s.width) (z : Int) :
    foldMasks (fun m acc => acc + schemeContract s eta gamma axis cap m)
      s.incidences.length cap [] z =
    z + ((words s.incidences.length).map (schemeContract s eta gamma axis cap)).sum := by
  rw [foldMasks_eq_boundedWeightMasks_sum,boundedWeightMasks_eq_filter_words]
  rw [sum_filter_of_zero]
  intro m hm hc
  exact schemeContract_eq_zero_of_weight_gt_cap s h eta gamma axis m ha ((mem_words _ _).mp hm) (by simpa using hc)

#print axioms foldMasks_schemeContract_eq_fullSum

end GIR.Counting
