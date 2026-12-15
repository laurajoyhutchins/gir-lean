import Lean
open Lean
namespace LeanVerification.AntiUnify

/-- A coarse index of compatible application spines. Retain the normalized
full declaration type, universe arity, outer head and application arity.
No pairwise comparison of the environment is needed. -/
abbrev ClusterKey := Nat × Expr × Name × Nat

private partial def stripLambdas (e : Expr) : Expr :=
  match e.consumeMData with
  | .lam _ _ b _ => stripLambdas b
  | e => e

def clusterKey (universes : Nat) (normalizedType body : Expr) : Option ClusterKey := do
  let body := stripLambdas body
  let .const head _ := body.getAppFn | none
  if body.getAppNumArgs == 0 then none
  else some (universes, normalizedType, head, body.getAppNumArgs)

/-- Deterministic bounded overlapping windows for oversized buckets. This
is a discovery heuristic, not a complete enumeration of all subgroups. -/
def clusterWindows (members : Array Name) : Array (Array Name) := Id.run do
  let members := members.qsort Name.lt
  let mut result := #[]
  let mut start := 0
  while start + 1 < members.size do
    let stop := min (start+8) members.size
    result := result.push (members.extract start stop)
    if stop == members.size then break
    start := stop-1
  return result

end LeanVerification.AntiUnify
