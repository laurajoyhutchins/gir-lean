import GIR.SAT.Sparsification.CanonicalSerialization
import GIR.Results.SparsifiedCount

/-! Canonical terminal serialization and geographic leaf service, independent of traversal. -/
namespace GIR.SAT.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

variable {n : Nat}

/-- Serialize a typed terminal and use the already implemented reduced
scheduled counter. No OAI.Algorithms.SubexponentialSAT.SAT.count call appears in the executable path. -/
def countCanonicalSparsificationLeaf (a b g : Nat) (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) : Option Nat :=
  GIR.SAT.Occurrence.countWithOccurrenceReduction a b g n (toGIR (canonicalRaw F))

end GIR.SAT.Sparsification
