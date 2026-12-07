import GIR.SAT.Sparsification
import GIR.Counting.Scheduled
import GIR.SAT.Reduction

/-! The scheduled geographic counter is the terminal service for raw
sparsification leaves. This is the executable boundary, not a claim of
totality or a finite-machine refinement. The same parameters must be chosen
from the original ambient dimension and passed to each leaf. -/
namespace GIR.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

variable {n : Nat}

/-- Count a raw terminal formula using occurrence reduction, the scheduled
GIR engine, and the multiplicity of unused ambient variables. -/
def scheduledLeaf (a b g : Nat) (F : RawCNF n) : Option Nat := do
  let f := toGIR F
  if !GIR.Reduction.validInput n f then none else
  let r := GIR.Reduction.reduce n f
  let c ← GIR.Counting.scheduledRun a b g r.n r.formula
  pure (2^r.unused*c)

end GIR.Sparsification
