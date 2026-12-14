import Lean
open Lean Meta Elab Command Term
namespace Levin.AntiUnify

structure Hole where
  var : Expr
  samples : Array Expr

-- Replace exact earlier sample expressions, not arbitrary definitional matches.
-- The reconstructed applications are subsequently checked independently.
def abstractSample (holes : Array Hole) (i : Nat) (e : Expr) : Expr :=
  e.replace fun sub => (holes.find? fun h => h.samples[i]! == sub).map (·.var)

-- Nat literals elaborate to OfNat.ofNat; erase the wrapper only when
-- the whole rewritten expression passes definitional equality and type checking.
def cleanNat (e : Expr) : MetaM Expr := do
  let t := e.replace fun sub =>
    if sub.isAppOfArity ``OfNat.ofNat 3 && sub.getAppArgs[0]!.isConstOf ``Nat then
      some sub.getAppArgs[1]! else none
  check t
  unless ← isDefEq e t do throwError "literal normalization not definitional"
  return t

abbrev Cont := Expr → Array Hole → MetaM Unit

-- Restricted first-order, application-spine anti-unification. Opaque binders
-- and differing heads are holes, never traversed under their scopes.
partial def generalize (xs : Array Expr) (holes : Array Hole) (k : Cont) : MetaM Unit := do
  let x := xs[0]!
  if xs.all (· == x) then return ← k x holes
  if let some h := holes.find? (·.samples == xs) then return ← k h.var holes
  let head := x.getAppFn
  let args := x.getAppArgs
  if head.isConst && !args.isEmpty && xs.all (fun e => e.getAppFn == head && e.getAppNumArgs == args.size) then
    let rec loop (i : Nat) (f : Expr) (hs : Array Hole) : MetaM Unit := do
      if i == args.size then k f hs else
        generalize (xs.map fun e => e.getAppArgs[i]!) hs fun a hs' => loop (i+1) (mkApp f a) hs'
    return ← loop 0 head holes
  let types ← xs.mapM inferType
  let ts := (types.toList.zipIdx.map fun (t,i) => abstractSample holes i t).toArray
  let t := ts[0]!
  check t
  for other in ts do
    unless ← isDefEq t other do throwError "incompatible disagreement types: {t} and {other}"
  withLocalDeclD (Name.mkSimple s!"au{holes.size}") t fun v =>
    k v (holes.push ⟨v,xs⟩)

-- Closed inputs only, with a shared constant-headed application at the root.
-- The result is a visible lambda and dependent function type, not a proof blob.
def propose (xs : Array Expr) : MetaM (Expr × Expr × Array (Array Expr)) := do
  if xs.size < 2 then throwError "need at least two inputs"
  for x in xs do
    if x.hasFVar || x.hasMVar || x.hasLooseBVars || x.hasLevelParam then
      throwError "only closed, monomorphic elaborated terms supported"
    check x
  let h := xs[0]!.getAppFn
  unless h.isConst && xs[0]!.getAppNumArgs > 0 && xs.all (fun x => x.getAppFn == h && x.getAppNumArgs == xs[0]!.getAppNumArgs) do
    throwError "no common constant-headed application"
  let result ← IO.mkRef (none : Option (Expr × Expr × Array (Array Expr)))
  generalize xs #[] fun body holes => do
    if holes.isEmpty then throwError "identical inputs; use exact extraction"
    check body
    let value ← cleanNat (← mkLambdaFVars (holes.map (·.var)) body)
    let type ← cleanNat (← inferType value)
    check value
    let arguments := xs.mapIdx fun i _ => holes.map fun h => h.samples[i]!
    for i in [:xs.size] do
      let app := mkAppN value arguments[i]!
      check app
      unless ← isDefEq (← inferType app) (← inferType xs[i]!) do throwError "result type mismatch"
      unless ← isDefEq app xs[i]! do throwError "reconstruction mismatch"
    result.set (some (value,type,arguments))
  let some r ← result.get | throwError "no proposal"
  return r

syntax (name := antiUnify) "#anti_unify " ident " [" term,+ "]" : command
elab_rules : command
  | `(#anti_unify $name:ident [$terms:term,*]) => do
    let (value, type, args, isProof) ← liftTermElabM do
      let xs ← terms.getElems.mapM fun stx => do
        let e ← elabTerm stx none
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      let (value,type,args) ← propose xs
      return (value,type,args,← isProp type)
    -- Kernel checks the proposed helper as an ordinary declaration.
    let nm := name.getId
    if isProof then
      liftCoreM <| addDecl (.thmDecl {name := nm, levelParams := [], type, value})
    else
      liftCoreM <| addAndCompile (.defnDecl {name := nm, levelParams := [], type, value, hints := .regular 0, safety := .safe})
    liftTermElabM do
      let typeS ← ppExpr type
      let valueS ← ppExpr value
      let rows ← args.mapM fun as => do
        let argsS ← as.mapM fun a => do return (← ppExpr a).pretty
        return Json.arr (argsS.map toJson)
      let j := Json.mkObj [("name",toJson nm.toString),("kind",toJson (if isProof then "theorem" else "def")),("type",toJson typeS.pretty),("value",toJson valueS.pretty),("arguments",Json.arr rows)]
      logInfo m!"ANTI_UNIFY {j.compress}"
end Levin.AntiUnify
