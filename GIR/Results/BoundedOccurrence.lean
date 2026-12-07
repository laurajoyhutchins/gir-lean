import GIR.SAT.Reduction
import GIR.Counting.GeographicCount

/-! Composition of the occurrence reduction with the geographic counting engine. -/
namespace GIR.Reduction
open GIR.Counting

/-- The geometric count receives the reduced formula, not the original
    formula. Multiply by the exact free-variable multiplicity. -/
def count3Run (g k d cap n : Nat) (f : Formula) : Option Nat := do
  if !validInput n f then none else
  let r := reduce n f
  let c ← GIR.Counting.countRun g k d cap r.n r.formula
  pure (2^r.unused*c)

#eval reduce 4 [[(0,true),(1,true)],[(0,false)]]
#eval count3Run 2 1 0 2 4 [[(0,true),(1,true)],[(0,false)]]
#eval count3Run 2 1 0 0 4 []

end GIR.Reduction
