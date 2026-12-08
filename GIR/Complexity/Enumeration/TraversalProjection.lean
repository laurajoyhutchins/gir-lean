import GIR.Counting.SchemeCounter

/-! A projection of the actual streamed loops, retaining order and duplicates.
No proof-only advice or mask list is constructed by the executable. -/
namespace GIR.Complexity.TraversalProjection
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval

theorem foldl_project (m : β → γ) (f : β → α → β) (g : γ → α → γ)
    (h : ∀ a x, m (f a x) = g (m a) x) (xs : List α) (z : β) :
    m (xs.foldl f z) = xs.foldl g (m z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, h]

theorem choices_project (m : β → γ) (f : List α → β → β)
    (g : List α → γ → γ) (h : ∀ xs a, m (f xs a) = g xs (m a))
    (ds : List (List α)) (pre : List α) (z : β) :
    m (foldChoices f ds pre z) = foldChoices g ds pre (m z) := by
  induction ds generalizing pre z with
  | nil => exact h _ _
  | cons dom rest ih =>
    simp only [foldChoices]
    apply foldl_project
    intro a v
    exact ih (v::pre) a

theorem masks_project (m : β → γ) (f : Mask → β → β)
    (g : Mask → γ → γ) (h : ∀ xs a, m (f xs a) = g xs (m a))
    (n cap : Nat) (pre : Mask) (z : β) :
    m (foldMasks f n cap pre z) = foldMasks g n cap pre (m z) := by
  induction n generalizing cap pre z with
  | zero => exact h _ _
  | succ n ih =>
    simp only [foldMasks]
    split <;> simp only [ih]

/-- Exact ordered projection of the reverse-cons traversal used by the
batch collector, including zero-polynomial records and repeated values. -/
theorem reverseCollector_project (s : Scheme I H) (cap : Nat)
    (emit : H → H → Nat → Mask → β) (project : β → γ) :
    (foldChoices (fun etaFlat acc =>
      (List.range s.width).foldl (fun acc axis =>
        foldChoices (fun gammaFlat acc =>
          foldMasks (fun mask acc => emit (s.unpack etaFlat) (s.unpack gammaFlat) axis mask :: acc)
            s.incidences.length cap [] acc) s.domains [] acc) acc) s.domains [] []).map project =
    foldChoices (fun etaFlat acc =>
      (List.range s.width).foldl (fun acc axis =>
        foldChoices (fun gammaFlat acc =>
          foldMasks (fun mask acc => project (emit (s.unpack etaFlat) (s.unpack gammaFlat) axis mask) :: acc)
            s.incidences.length cap [] acc) s.domains [] acc) acc) s.domains [] [] := by
  change (List.map project) (foldChoices _ _ _ _) = foldChoices _ _ _ (List.map project [])
  apply choices_project
  intro eta acc
  apply foldl_project
  intro a axis
  apply choices_project
  intro gamma z
  apply masks_project
  intro mask bs
  rfl

#print axioms reverseCollector_project
end GIR.Complexity.TraversalProjection
