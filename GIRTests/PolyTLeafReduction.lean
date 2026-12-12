import GIR.Complexity.Composition.PolyTLeafResources

open GIR.Complexity.PolyTOccurrenceRun

-- Source occurrences, not distinct literals, determine the copy IDs.
example : reduced ([(),(),(),()], [[(1,true),(1,false)],[(1,true),(0,false)]]) =
    ([(),(),(),()], [[(0,true),(1,false)],[(2,true),(3,false)],
      [(0,false),(1,true)],[(1,false),(2,true)],[(2,false),(0,true)]],2) := by decide

-- Unused variables and empty clauses are different cases.
example : reduced ([(),(),()], []) = ([],[],3) := by decide
example : reduced ([(),(),()], [[]]) = ([],[[]],3) := by decide
example : reduced ([],[[]]) = ([],[[]],0) := by decide

-- Singleton groups do not generate implication cycles.
example : reduced ([(),(),()], [[(2,false),(0,true)]]) =
    ([(),()], [[(0,false),(1,true)]],1) := by decide

-- Exact free-variable multiplier, including zero count.
example : finalize (([(),(),(),()], [[(1,true),(0,true)]]),3) = 12 := by decide
example : finalize (([(),(),(),()], [[(1,true),(0,true)]]),0) = 0 := by decide
