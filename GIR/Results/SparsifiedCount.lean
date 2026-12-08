import GIR.SAT.Sparsification
import GIR.Results.ScheduledOccurrence

/-! The scheduled geographic counter is the terminal service for raw
sparsification leaves. This is the executable boundary, not a claim of
totality or a finite-machine refinement. The same parameters must be chosen
from the original ambient dimension and passed to each leaf. -/
namespace GIR.SAT.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

variable {n : Nat}

/-- Count a raw terminal formula using occurrence reduction, the scheduled
GIR engine, and the multiplicity of unused ambient variables. -/
def countSparsificationLeaf (a b g : Nat) (F : RawCNF n) : Option Nat :=
  GIR.SAT.Occurrence.countWithOccurrenceReduction a b g n (toGIR F)

end GIR.SAT.Sparsification
