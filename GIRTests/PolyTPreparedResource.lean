import GIR.Complexity.Composition.PolyTPreparedDimensions

open Groundwork Groundwork.Stepped GIR.Geography GIR.Counting
open GIR.Complexity.PolyTDenseTraversal GIR.Complexity.PolyTPreparationRun

private def check (p : Prepared) (c fuel : Nat) : IO Unit := do
  let q := (encodePrepared p,c)
  let machine := body GIR.Complexity.PolyTContractionRun.machine
  let expected := (countWithScheme (preparedView p) c).toNat
  let result := machine.out (machine.run q fuel)
  unless result == some expected do
    throw (IO.userError s!"prepared counter mismatch: {result} versus {expected}")

#eval do
  check (directPrepared 2 1 2 [[(0,true),(1,false)],[(1,true)]]) 0 20000
  check (directPrepared 2 1 1 [[]]) 0 20000
  check (directPrepared 2 1 2 []) 0 20000
  check (prepare (place 2 1 2 [[0],[1]]) 0 [[(0,true)],[(1,false)]]) 1 200000
  IO.println "4 complete prepared counter versus original signed traversal fixtures passed"

-- Regression: the derived resource composition agrees with the existing
-- executable's four nested cursor constructors.
example (p : PreparedOutput) (b : Budget) :
    totalBudget p b = choiceBudget p (axisBudget p (choiceBudget p (maskBudget p b))) := rfl

example : preparedTimeDegree = 8 := rfl
example : preparedTimeCoefficient = 40372 := rfl

-- The local mass exponent is data, not an existential polynomial choice.
-- This synthetic identity allowance tests composition, not a bound on GIR's
-- actual assignment fragment.
example : (preparedStorageWitness (fun n => n) PBWitness.id').degree = 6 := rfl

example (P : Nat → Nat) (hP : PBWitness P) (E : Nat) :
    preparedStorageBound P E ≤ (preparedStorageWitness P hP).scale *
      (E+1)^(preparedStorageWitness P hP).degree :=
  (preparedStorageWitness P hP).le_separate E
