import GIR.Counting.DegreeAccounting
import GIR.Counting.MaskEnumeration

/-! Replace the full selection sum by the actual bounded streaming fold. -/
namespace GIR.Counting
open GIR.RobustRetrieval

theorem boundedWeightMasks_eq_filter_words (n cap : Nat) :
    boundedWeightMasks n cap = (words n).filter (fun w => weight w ≤ cap) := by
  induction n generalizing cap with
  | zero => simp [boundedWeightMasks,words,weight]
  | succ n ih =>
    simp only [boundedWeightMasks,words,List.filter_append,List.filter_map]
    have hf : ((words n).filter ((fun w => decide (weight w ≤ cap)) ∘ (false :: ·))) =
        (words n).filter (fun w => weight w ≤ cap) := by
      apply List.filter_congr
      intro w _
      simp [weight]
    rw [hf,← ih cap]
    by_cases hc : cap = 0
    · subst cap
      have ht : ((words n).filter ((fun w => decide (weight w ≤ 0)) ∘ (true :: ·))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro w _
        simp [weight]
      rw [ht]
      rfl
    · have ht : ((words n).filter ((fun w => decide (weight w ≤ cap)) ∘ (true :: ·))) =
          (words n).filter (fun w => weight w ≤ cap-1) := by
        apply List.filter_congr
        intro w _
        change decide (1 + weight w ≤ cap) = decide (weight w ≤ cap-1)
        have he : (1 + weight w ≤ cap) ↔ (weight w ≤ cap-1) := by omega
        simp [he]
      rw [ht,← ih (cap-1)]
      simp [hc]

private theorem sum_filter_of_zero (xs : List α) (p : α → Bool) (f : α → Int)
    (h : ∀ x ∈ xs, p x = false → f x = 0) :
    ((xs.filter p).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun y hy hp => h y (by simp [hy]) hp)
    cases hp : p x <;> simp [hp,ht,h x (by simp)]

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

#print axioms boundedWeightMasks_eq_filter_words
#print axioms foldMasks_schemeContract_eq_fullSum

/-! Compatibility names for active dependent milestones. Use canonical names in new proofs. -/
abbrev lowMasks_filter_words := @boundedWeightMasks_eq_filter_words
abbrev schemeContract_foldMasks_full := @foldMasks_schemeContract_eq_fullSum

end GIR.Counting
