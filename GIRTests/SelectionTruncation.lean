import GIR.Counting.SelectionTruncation

open GIR.Scheme

open GIR.Algebra

namespace GIRTests
open GIR.Counting GIR.RobustRetrieval

/-- Two identical incidence entries deliberately exercise occurrence multiplicity. -/
private def repeatScheme : Scheme Nat Unit where
  width := 2
  colors := 2
  variables := [[1,0]]
  predicates := [[0,0]]
  incidences := [0,0]
  edge := fun _ => (0,0)
  positive := fun _ => true
  terms := fun _ => [{varId := 0, coefficient := 1, degree := [1,0]}]
  adviceConstant := fun _ _ => 0
  domains := []
  unpack := fun _ => ()
  localChecks := fun _ _ _ _ _ => true
  advice := fun _ => ()

-- The full coefficient really exists and is negative; exclusion is not cancellation.
example : product 2 ((List.range 2).map fun c =>
    schemeClusterSum repeatScheme () () 0 c [(0,true),(0,true)]) = [([2,0],-1)] := by decide
example : schemeContract repeatScheme () () 0 1 [true,true] = 0 := by decide
example : schemeContract repeatScheme () () 0 2 [true,true] = -1 := by decide
example : schemeContract repeatScheme () () 0 1 [true,false] = 1 := by decide
example : foldMasks (fun m acc => acc + schemeContract repeatScheme () () 0 1 m) 2 1 [] (-4) =
    -4 + ((words 2).map (schemeContract repeatScheme () () 0 1)).sum := by decide
example : boundedWeightMasks 3 0 = (words 3).filter (fun w => weight w ≤ 0) := by decide
example : boundedWeightMasks 3 4 = (words 3).filter (fun w => weight w ≤ 4) := by decide

private theorem repeatScheme_valid : SchemeValid repeatScheme 1 1 [[(0,true),(0,true)]] := by
  constructor
  · decide
  · decide
  · decide
  · intro a ha
    simp [repeatScheme] at ha
    rcases ha with rfl | rfl <;> decide
  · decide
  · intro i hi; simp [repeatScheme]
  · intro i hi t ht
    simp [repeatScheme] at ht
    subst t
    decide
  · intro i hi t ht
    simp [repeatScheme] at ht
    subst t
    refine ⟨by decide, ?_⟩
    intro axis ha
    have h : axis < 2 := ha
    have haxis : axis = 0 ∨ axis = 1 := by omega
    rcases haxis with rfl | rfl <;> simp [repeatScheme]
  · intro i hi t ht axis ha
    simp [repeatScheme] at ht
    subst t
    exact Or.inr rfl
  · decide
  · intro x i hi axis ha
    have h : axis < 2 := ha
    have haxis : axis = 0 ∨ axis = 1 := by omega
    rcases haxis with rfl | rfl <;> cases hx : x 0 <;>
      simp [repeatScheme, schemeLinearPart_unfold, scalar, insertTerm, atOne, hx]
  · intros; rfl
  · decide
  · intro x
    refine ⟨[], by decide, rfl, ?_⟩
    intro other ho _
    simpa [repeatScheme,adviceVectors] using ho
  · intro x axis ha eta he _
    refine ⟨[], by decide, rfl, ?_⟩
    intro other ho _
    simpa [repeatScheme,adviceVectors] using ho
  · intros; rfl

example : schemeContract repeatScheme () () 0 1 [true,true] = 0 :=
  schemeContract_eq_zero_of_weight_gt_cap repeatScheme repeatScheme_valid () () 0 [true,true] (by decide) (by decide) (by decide)

example (z : Int) : foldMasks (fun m acc => acc + schemeContract repeatScheme () () 0 1 m) 2 1 [] z =
    z + ((words 2).map (schemeContract repeatScheme () () 0 1)).sum :=
  foldMasks_schemeContract_eq_fullSum repeatScheme repeatScheme_valid () () 0 (by decide) z

#print axioms repeatScheme_valid
end GIRTests
