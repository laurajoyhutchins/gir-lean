import GIR.Counting.DegreeAccounting
import GIR.Counting.MaskEnumeration
import GIR.Foundations.FiniteSums

open GIR.Scheme

open GIR.Algebra

/-! Replace the full selection sum by the actual bounded streaming fold. -/
namespace GIR.Counting
open GIR.RobustRetrieval

/-- The actual loop sums all full-width selections exactly, because every
omitted term is zero before any cross-selection cancellation. -/
theorem foldMasks_schemeContract_eq_fullSum (s : Scheme I H) (h : SchemeValid s n cap f)
    (eta gamma : H) (axis : Nat) (ha : axis < s.width) (z : Int) :
    foldMasks (fun m acc => acc + schemeContract s eta gamma axis cap m)
      s.incidences.length cap [] z =
    z + ((words s.incidences.length).map (schemeContract s eta gamma axis cap)).sum := by
  rw [foldMasks_eq_boundedWeightMasks_sum,boundedWeightMasks_eq_filter_words]
  rw [GIR.FiniteSums.sum_filter_of_zero]
  intro m hm hc
  exact schemeContract_eq_zero_of_weight_gt_cap s h eta gamma axis m ha ((mem_words _ _).mp hm) (by simpa using hc)

#print axioms foldMasks_schemeContract_eq_fullSum

end GIR.Counting
