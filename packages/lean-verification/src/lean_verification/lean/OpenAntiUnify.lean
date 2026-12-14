import AntiUnify
open Lean Meta Elab Term Tactic
namespace Levin.AntiUnify

-- Compute the transitive closure of free variables of the proposed value
-- AND its type. Keep original local declaration order (dependency order).
-- Local lets are deliberately refused rather than silently generalized.
def captures (e : Expr) : MetaM (Array Expr) := do
  let mut s := collectFVars (collectFVars {} e) (← inferType e)
  let mut i := 0
  while i < s.fvarIds.size do
    let d ← s.fvarIds[i]!.getDecl
    if d.isLet then throwError "local let capture not supported: {d.userName}"
    s := collectFVars s d.type
    i := i+1
  let ids ← sortFVarIds s.fvarIds
  return ids.map mkFVar

-- Same-context open terms. Preserve shared local variables as captures;
-- generalize disagreements using the original typed application-spine engine.
-- Captures are prepended, so types of generalized holes may depend on them.
def proposeOpen (xs : Array Expr) : MetaM (Expr × Expr × Array (Array Expr) × Nat) := do
  if xs.size < 2 then throwError "need at least two inputs"
  for x in xs do
    if x.hasMVar || x.hasLooseBVars || x.hasLevelParam then
      throwError "only fully elaborated monomorphic terms supported"
    check x
  let h := xs[0]!.getAppFn
  unless h.isConst && xs[0]!.getAppNumArgs > 0 && xs.all (fun x => x.getAppFn == h && x.getAppNumArgs == xs[0]!.getAppNumArgs) do
    throwError "no common constant-headed application"
  let result ← IO.mkRef (none : Option (Expr × Expr × Array (Array Expr) × Nat))
  generalize xs #[] fun body holes => do
    check body
    let partialValue ← mkLambdaFVars (holes.map (·.var)) body
    let cs ← captures partialValue
    -- Disallow accidentally capturing a generated hole in the closure.
    if cs.any (fun c => holes.any (fun h => h.var == c)) then
      throwError "hole escaped abstraction"
    let value ← cleanNat (← mkLambdaFVars cs partialValue)
    let type ← cleanNat (← inferType value)
    if value.hasFVar || type.hasFVar || value.hasMVar || type.hasMVar || value.hasLevelParam || type.hasLevelParam then
      throwError "proposal is not a closed monomorphic declaration"
    check value
    check type
    let args := xs.mapIdx fun i _ => cs ++ holes.map (fun h => h.samples[i]!)
    for i in [:xs.size] do
      let app := mkAppN value args[i]!
      check app
      unless ← isDefEq (← inferType app) (← inferType xs[i]!) do throwError "result type mismatch"
      unless ← isDefEq app xs[i]! do throwError "reconstruction mismatch"
    result.set (some (value,type,args,cs.size))
  let some r ← result.get | throwError "no proposal"
  return r

-- Instrumentation in a scratch copy only. No new declarations in the goal's
-- environment. The printed candidate must be replayed under the original import.
elab "anti_unify_open " name:ident " [" terms:term,+ "]" : tactic => withMainContext do
  let saved ← saveState
  try
    let xs ← terms.getElems.mapM fun stx => do
      let e ← Term.elabTerm stx none
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let (value,type,args,n) ← proposeOpen xs
    let typeS ← ppExpr type
    let valueS ← ppExpr value
    let rows ← args.mapM fun as => do
      let argsS ← as.mapM fun a => do return (← ppExpr a).pretty
      return Json.arr (argsS.map toJson)
    let localValue := value.beta (args[0]!.extract 0 n)
    check localValue
    let localType ← inferType localValue
    let localTypeS ← ppExpr localType
    let localValueS ← ppExpr localValue
    let j := Json.mkObj [("name",toJson name.getId.toString),("kind",toJson (if ← isProp type then "theorem" else "def")),("type",toJson typeS.pretty),("value",toJson valueS.pretty),("arguments",Json.arr rows),("captures",toJson n),("explicit",toJson true),("localType",toJson localTypeS.pretty),("localValue",toJson localValueS.pretty)]
    saved.restore true
    logInfo m!"OPEN_ANTI_UNIFY {j.compress}"
  catch ex =>
    saved.restore true
    throw ex
end Levin.AntiUnify
