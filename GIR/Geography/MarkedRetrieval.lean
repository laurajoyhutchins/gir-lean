import GIR.Geography.Prepared

open GIR.Algebra

/-! Local/remote polynomial view of a prepared linear decoder. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

def linearPart (p : Prepared) (eta : Hints) (axis : Nat) (remote : Bool)
    (i : Incidence) (x : Nat → Bool) : Poly :=
  let u := 2*p.placement.k
  let c := if remote then 0 else GIR.Linear.constant i.mask p.d
    (fun s => lookup p.keys eta[i.copy]! s)
  i.terms.foldl (fun acc t =>
    if (t.degree[axis]! != 0) == remote && x t.varId then
      insertTerm t.degree t.coefficient acc else acc) (scalar u c)

end GIR.Counting
