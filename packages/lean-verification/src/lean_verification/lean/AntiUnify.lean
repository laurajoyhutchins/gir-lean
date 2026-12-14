import Lean

/-! Typed application-spine generalization for elaborated terms in one context.
Closed terms are the special case with no captured local variables. -/
namespace LeanVerification.AntiUnify
open Lean Meta

structure Proposal where
  value : Expr
  type : Expr
  arguments : Array (Array Expr)
  captureCount : Nat
  deriving Inhabited

private structure Hole where
  var : Expr
  samples : Array Expr

private def abstractSample (holes : Array Hole) (i : Nat) (e : Expr) : Expr :=
  e.replace fun sub => (holes.find? fun h => h.samples[i]! == sub).map (·.var)

private def commonApplication (xs : Array Expr) : Bool :=
  let x := xs[0]!
  let head := x.getAppFn
  head.isConst && x.getAppNumArgs > 0 &&
    xs.all (fun e => e.getAppFn == head && e.getAppNumArgs == x.getAppNumArgs)

private partial def generalize (xs : Array Expr) (holes : Array Hole)
    (k : Expr → Array Hole → MetaM Proposal) : MetaM Proposal := do
  let x := xs[0]!
  if xs.all (· == x) then return ← k x holes
  if let some h := holes.find? (·.samples == xs) then return ← k h.var holes
  if commonApplication xs then
    let rec loop (i : Nat) (f : Expr) (hs : Array Hole) : MetaM Proposal := do
      if i == x.getAppNumArgs then k f hs else
        generalize (xs.map fun e => e.getAppArgs[i]!) hs fun a hs' =>
          loop (i+1) (mkApp f a) hs'
    return ← loop 0 x.getAppFn holes
  let types ← xs.mapM inferType
  let ts := types.mapIdx fun i t => abstractSample holes i t
  let t := ts[0]!
  check t
  for other in ts do
    unless ← isDefEq t other do throwError "incompatible disagreement types: {t} and {other}"
  withLocalDeclD (Name.mkSimple s!"au{holes.size}") t fun v =>
    k v (holes.push ⟨v,xs⟩)

/-- Include transitive dependencies in local declaration order. -/
private def captures (e : Expr) : MetaM (Array Expr) := do
  let mut s := collectFVars (collectFVars {} e) (← inferType e)
  let mut i := 0
  while i < s.fvarIds.size do
    let d ← s.fvarIds[i]!.getDecl
    if d.isLet then throwError "local let capture not supported: {d.userName}"
    s := collectFVars s d.type
    i := i+1
  return (← sortFVarIds s.fvarSet.toArray).map mkFVar

-- Literal normalization is retained only after a definitional equality check.
private def normalizeLiterals (e : Expr) : MetaM Expr := do
  let t := e.replace fun sub =>
    if sub.isAppOfArity ``OfNat.ofNat 3 && sub.getAppArgs[0]!.isConstOf ``Nat then
      some sub.getAppArgs[1]! else none
  check t
  unless ← isDefEq e t do throwError "literal normalization not definitional"
  return t

/-- Infer a closed helper and check every specialization. Explicit universe
parameters are retained by the declaration adapter. -/
def propose (xs : Array Expr) (levels : List Name := []) : MetaM Proposal := do
  if xs.size < 2 then throwError "need at least two inputs"
  for x in xs do
    if x.hasMVar || x.hasLooseBVars || !(collectLevelParams {} x).params.all levels.contains then
      throwError "only fully elaborated terms supported"
    check x
  unless commonApplication xs do throwError "no common constant-headed application"
  generalize xs #[] fun body holes => do
    check body
    let partialValue ← mkLambdaFVars (holes.map (·.var)) body
    let cs ← captures partialValue
    if cs.any (fun c => holes.any (fun h => h.var == c)) then
      throwError "hole escaped abstraction"
    let value ← normalizeLiterals (← mkLambdaFVars cs partialValue)
    let type ← normalizeLiterals (← inferType value)
    if value.hasFVar || type.hasFVar || value.hasMVar || type.hasMVar ||
        !(collectLevelParams (collectLevelParams {} value) type).params.all levels.contains then
      throwError "proposal is not closed in the supplied context"
    check value
    check type
    let arguments := xs.mapIdx fun i _ => cs ++ holes.map (fun h => h.samples[i]!)
    for i in [:xs.size] do
      let app := mkAppN value arguments[i]!
      check app
      unless ← isDefEq (← inferType app) (← inferType xs[i]!) do
        throwError "result type mismatch"
      unless ← isDefEq app xs[i]! do throwError "reconstruction mismatch"
    return { value, type, arguments, captureCount := cs.size }

end LeanVerification.AntiUnify
