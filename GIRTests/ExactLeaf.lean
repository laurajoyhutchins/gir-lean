import GIR.Results.ExactLeaf

/-! Regression checks of the exact public leaf theorem and its composition
with occurrence reduction. The small oracle computations below take place
in the proof, not in the scheduled executable. We deliberately do not
evaluate the enormous asymptotic schedule on these fixtures. -/
namespace GIRTests.ExactLeaf
open GIR.Counting GIR.SAT.Occurrence GIR.Geography

-- The full admitted domain includes zero-dimensional instances.
example : countGeographicScheduled 1 3 2 0 [] = some 1 := by
  rw [countGeographicScheduled_eq_some_modelCount 1 3 2 0 [] (by decide) (by decide) (by decide) (by decide)] <;> decide

example : countGeographicScheduled 1 3 2 0 [[]] = some 0 := by
  rw [countGeographicScheduled_eq_some_modelCount 1 3 2 0 [[]] (by decide) (by decide) (by decide) (by decide)] <;> decide

-- Declared but unused variables remain part of the count.
example : countGeographicScheduled 1 3 2 4 [[(0,true)]] = some 8 := by
  rw [countGeographicScheduled_eq_some_modelCount 1 3 2 4 [[(0,true)]] (by decide) (by decide) (by decide) (by decide)] <;> decide

example : countWithOccurrenceReduction 1 3 2 4 [] = some 16 := by
  rw [countWithOccurrenceReduction_eq_some_modelCount 1 3 2 4 [] (by decide) (by decide) (by decide) (by decide)] <;> decide

-- Repeated literal positions, tautologies and unused variables.
example : countWithOccurrenceReduction 1 3 2 5
    [[(2,true),(2,false),(2,true)],[(4,false)]] = some 16 := by
  rw [countWithOccurrenceReduction_eq_some_modelCount 1 3 2 5
    [[(2,true),(2,false),(2,true)],[(4,false)]]
    (by decide) (by decide) (by decide) (by decide)] <;> decide

example : countWithOccurrenceReduction 1 3 2 5
    [[(2,true),(2,false),(2,true)],[],[(4,false)]] = some 0 := by
  rw [countWithOccurrenceReduction_eq_some_modelCount 1 3 2 5
    [[(2,true),(2,false),(2,true)],[],[(4,false)]]
    (by decide) (by decide) (by decide) (by decide)] <;> decide

-- Parameter refusal is evaluated directly, before preparation.
example : countGeographicScheduled 0 3 2 1 [[(0,true)]] = none := by
  simp [countGeographicScheduled]

example : countGeographicScheduled 1 2 2 1 [[(0,true)]] = none := by
  simp [countGeographicScheduled]

example : countGeographicScheduled 1 3 1 1 [[(0,true)]] = none := by
  simp [countGeographicScheduled]

end GIRTests.ExactLeaf
