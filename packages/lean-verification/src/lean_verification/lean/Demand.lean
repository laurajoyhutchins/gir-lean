/-! Advisory demand discovery and a kernel-checked let-sinking proposal.
Appended to the shared elaborated environment inspector. -/
namespace GIRInspect
open Lean Meta

private def branchArgs? (e : Expr) : Option (Expr × Array Expr) := do
  let e := e.consumeMData
  let f := e.getAppFn
  let .const n _ := f | none
  let args := e.getAppArgs
  if (n == ``ite && args.size == 5) || (n == ``cond && args.size == 4) then
    some (f, args)
  else none

/-- Only sink a let when the condition, result type, decision procedure and
other branch do not refer to its bound variable. Substitution shifts outer
indices as necessary; no dependent branch is silently coerced. -/
private def sinkLet (n : Name) (t v b : Expr) (nd : Bool) : Option Expr := do
  let (f, args) ← branchArgs? b
  let i := args.size - 2
  let j := args.size - 1
  let left := args[i]!.hasLooseBVar 0
  let right := args[j]!.hasLooseBVar 0
  if left == right || (args.extract 0 i).any (fun a => a.hasLooseBVar 0) then none
  else
    let k := if left then i else j
    some (mkAppN f ((args.map (fun a => a.instantiate1 v)).set! k
      (.letE n t v args[k]! nd)))

private partial def sinkLets (e : Expr) : Expr × Nat :=
  match e with
  | .letE n t v b nd =>
    let (v, a) := sinkLets v
    let (b, c) := sinkLets b
    match sinkLet n t v b nd with
    | some r => (r, a+c+1)
    | none => (.letE n t v b nd, a+c)
  | .app f a =>
    let (f, i) := sinkLets f
    let (a, j) := sinkLets a
    (.app f a, i+j)
  | .lam n t b bi =>
    let (b, i) := sinkLets b
    (.lam n t b bi, i)
  | .mdata d b =>
    let (b, i) := sinkLets b
    (.mdata d b, i)
  | .proj n i b =>
    let (b, j) := sinkLets b
    (.proj n i b, j)
  | _ => (e, 0)

private partial def stripLambdas (e : Expr) : Expr :=
  match e.consumeMData with
  | .lam _ _ b _ => stripLambdas b
  | e => e

private def scopedRefs (env : Environment) (scope : Std.HashSet Name)
    (fuel : Nat) (e : Expr) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut frontier := e.getUsedConstants
  for depth in [:fuel+1] do
    let mut next := #[]
    for n in frontier do
      unless seen.contains n do
        seen := seen.insert n
        if depth < fuel && scope.contains n then
          if let some (.defnInfo d) := env.find? n then
            next := next ++ d.value.getUsedConstants
    frontier := next
  return seen.toArray.qsort Name.lt

private def expensive (ns : Array Name) : Bool :=
  ns.any (fun n => n == ``List.replicate || n == ``List.map || n == ``List.range ||
    n == ``HPow.hPow || n == ``Nat.pow)

private partial def inspectDemand (env : Environment) (scope : Std.HashSet Name)
    (e : Expr) : Array Json := Id.run do
  let mut findings := #[]
  if let some (_, args) := branchArgs? e then
    let refs (a : Expr) := scopedRefs env scope 3 a |>.filter scope.contains |>.map Name.toString
    findings := findings.push (Json.mkObj [
      ("kind", toJson "branch-dependencies"), ("condition", toJson (refs args[1]!)),
      ("then", toJson (refs args[args.size-2]!)), ("else", toJson (refs args[args.size-1]!))])
  match e with
  | .app .. =>
    let args := e.getAppArgs
    if let .const n _ := e.getAppFn then
      if n == ``List.replicate && args.size == 3 then
        findings := findings.push (Json.mkObj [("kind", toJson "replication")])
      if n == ``List.map && args.size == 4 then
        if let .lam _ _ b _ := args[2]!.consumeMData then
          unless b.hasLooseBVar 0 do
            findings := findings.push (Json.mkObj [("kind", toJson "constant-map")])
      if n == ``LT.lt || n == ``LE.le || n == ``Nat.blt then
        if args.any (fun a => expensive (scopedRefs env scope 3 a)) then
          findings := findings.push (Json.mkObj [("kind", toJson "bounded-comparison")])
      if n == ``List.filter && args.size == 3 then
        if expensive (scopedRefs env scope 3 args[2]!) then
          findings := findings.push (Json.mkObj [("kind", toJson "filtered-materialization")])
      if scope.contains n then
        if let some (.defnInfo d) := env.find? n then
          if (branchArgs? (stripLambdas d.value)).isSome &&
              args.any (fun a => expensive (scopedRefs env scope 3 a)) then
            findings := findings.push (Json.mkObj [("kind", toJson "branch-argument-materialization"),
              ("callee", toJson n.toString)])
    for a in args do
      findings := findings ++ inspectDemand env scope a
    if !e.getAppFn.isConst then
      findings := findings ++ inspectDemand env scope e.getAppFn
  | .letE _ _ v b _ => findings := findings ++ inspectDemand env scope v ++ inspectDemand env scope b
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => findings := findings ++ inspectDemand env scope b
  | _ => pure ()
  return findings

/-- Verify an equality in a disposable kernel environment, never by a
pretty-printed or syntactic equality test. The proposal is not installed. -/
private def checkSink (c : DefinitionVal) (v : Expr) : MetaM Json := do
  let env ← getEnv
  let name := `_demandProbe.sink
  if env.contains name then throwError "demand probe name already exists"
  let lhs := mkConst c.name (c.levelParams.map Level.param)
  let type ← mkEq lhs v
  let value ← mkEqRefl lhs
  let .ok _ := env.addDeclCore 2000000 4096 (.thmDecl {
    name, levelParams := c.levelParams, type, value }) none
    | throwError "kernel rejected let-sinking equality"
  return Json.mkObj [("status", toJson "kernel-checked"), ("value", toJson (← ppExpr v).pretty)]

/-! Bounded, advisory projection demand over elaborated expressions. -/

private abbrev FieldPath := List (Name × Nat)
private abbrev FieldUse := Nat × FieldPath
private abbrev Observation := Nat × FieldPath × String
private structure FieldDemand where
  uses : Array FieldUse := #[]
  observations : Array Observation := #[]
  observers : Array Name := #[]
  calls : Array Name := #[]
  materializers : Array Name := #[]
  unexpanded : Array Name := #[]
  remaining : Nat := 20000
  truncated : Bool := false

private def fieldStep (env : Environment) (n : Name) (us : List Level)
    (args : Array Expr) (scope : Std.HashSet Name) : Option Expr := do
  if !scope.contains n then none else
    let some (.defnInfo d) := env.find? n | none
    if d.safety != .safe || d.levelParams.length != us.length then none else
      some ((d.value.instantiateLevelParams d.levelParams us).beta args)

/-- A bounded symbolic walk, not a strictness analysis of the native runtime.
Unknown applications conservatively consume all their arguments. Constructor
selection routes a projection to just the selected field. A budget exhaustion
marks the result incomplete, so absence of a field is not a negative fact. -/
private partial def collectFields (env : Environment) (scope : Std.HashSet Name)
    (xs : Array Expr) (fuel : Nat) (e : Expr) (path : FieldPath := []) (mode : String := "full") : StateM FieldDemand Unit := do
  let s ← get
  if s.remaining == 0 then
    set { s with truncated := true }
    return
  set { s with remaining := s.remaining - 1 }
  match e.consumeMData with
  | .fvar _ =>
    if let some i := xs.idxOf? e.consumeMData then
      modify fun s => { s with
        uses := if s.uses.contains (i,path) then s.uses else s.uses.push (i,path),
        observations := if s.observations.contains (i,path,mode) then s.observations else s.observations.push (i,path,mode) }
  | .proj n i b => collectFields env scope xs fuel b ((n,i)::path) mode
  | .letE _ t v b _ =>
    if fuel > 0 then
      collectFields env scope xs (fuel-1) (b.instantiate1 v) path mode
    else
      collectFields env scope xs fuel t
      collectFields env scope xs fuel v
      collectFields env scope xs fuel b
  | .lam _ t b _ | .forallE _ t b _ =>
    collectFields env scope xs fuel t
    collectFields env scope xs fuel b
  | .app .. | .const .. =>
    let e := e.consumeMData
    let f := e.getAppFn
    let args := e.getAppArgs
    if let .const n us := f then
      if let some p := env.getProjectionFnInfo? n then
        if args.size == p.numParams+1 then
          if let some (.ctorInfo c) := env.find? p.ctorName then
            collectFields env scope xs fuel args[p.numParams]! ((c.induct,p.i)::path) mode
            return
      if let some (.ctorInfo c) := env.find? n then
        if let (ty,i)::rest := path then
          if ty == c.induct && i < c.numFields && args.size == c.numParams+c.numFields then
            collectFields env scope xs fuel args[c.numParams+i]! rest mode
            return
      if path.isEmpty && args.size == 2 && (n == ``List.length || n == ``List.isEmpty) then
        modify fun s => { s with observers := if s.observers.contains n then s.observers else s.observers.push n }
        collectFields env scope xs fuel args[1]! [] (if n == ``List.length then "cardinality" else "emptiness")
        return
      if expensive #[n] then
        modify fun s => { s with materializers := if s.materializers.contains n then s.materializers else s.materializers.push n }
      if path.isEmpty && mode != "full" && n == ``List.map && args.size == 4 then
        collectFields env scope xs fuel args[3]! [] mode
        return
      if scope.contains n then
        modify fun s => { s with calls := if s.calls.contains n then s.calls else s.calls.push n }
        if fuel > 0 then
          if let some body := fieldStep env n us args scope then
            collectFields env scope xs (fuel-1) body path mode
            return
        modify fun s => { s with unexpanded := if s.unexpanded.contains n then s.unexpanded else s.unexpanded.push n }
    else
      collectFields env scope xs fuel f
    for a in args do collectFields env scope xs fuel a
  | _ => pure ()

/-- Expose only the outer conditional through lets and first-party calls.
The expression is still in the original parameter telescope. -/
private partial def exposeFieldBranch (env : Environment) (scope : Std.HashSet Name)
    (fuel : Nat) (e : Expr) : Option (Array Expr) := do
  if let some (_, args) := branchArgs? e then return args
  if fuel == 0 then none else
    match e.consumeMData with
    | .letE _ _ v b _ => exposeFieldBranch env scope (fuel-1) (b.instantiate1 v)
    | e =>
      let .const n us := e.getAppFn | none
      let body ← fieldStep env n us e.getAppArgs scope
      exposeFieldBranch env scope (fuel-1) body

private def fieldUseJson (u : FieldUse) : Json :=
  Json.mkObj [("argument", toJson u.1), ("path", toJson (u.2.map fun (n,i) => s!"{n}.{i}"))]

private def summarizeFields (env : Environment) (scope : Std.HashSet Name)
    (xs : Array Expr) (es : Array Expr) : FieldDemand :=
  ((es.forM fun e => collectFields env scope xs 5 e).run {}).2

private def fieldSummaryJson (s : FieldDemand) : Json :=
  Json.mkObj [("uses", toJson (s.uses.map fieldUseJson)),
    ("observations", toJson (s.observations.map fun (o : Observation) => Json.mkObj [
      ("argument", toJson o.1), ("path", toJson (o.2.1.map fun (n,j) => s!"{n}.{j}")), ("mode", toJson o.2.2)])),
    ("observers", toJson (s.observers.qsort Name.lt |>.map Name.toString)), ("truncated", toJson s.truncated),
    ("calls", toJson (s.calls.qsort Name.lt |>.map Name.toString)),
    ("materializers", toJson (s.materializers.qsort Name.lt |>.map Name.toString)),
    ("unexpanded", toJson (s.unexpanded.qsort Name.lt |>.map Name.toString))]

private def fieldDemandReport (env : Environment) (scope : Std.HashSet Name)
    (d : DefinitionVal) : MetaM (Json × Bool) := do
  lambdaTelescope d.value fun xs body => do
    let labels ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName.toString
    let summary := summarizeFields env scope xs
    let all := summary #[body]
    let branchArgs := exposeFieldBranch env scope 5 body
    let branch := match branchArgs with
      | none => Json.null
      | some args => Json.mkObj [("guard", fieldSummaryJson (summary (args.extract 0 (args.size-2)))),
        ("then", fieldSummaryJson (summary #[args[args.size-2]!])), ("else", fieldSummaryJson (summary #[args[args.size-1]!]))]
    return (Json.mkObj [("arguments", toJson labels), ("all", fieldSummaryJson all), ("branch", branch)],
      branchArgs.isSome || !all.observers.isEmpty || all.uses.any (fun u => !u.2.isEmpty))


/-- Limit unfolding to the argument of a recognized observer. A safe alias
is only exposed if its outermost result is a supported list producer. -/
private partial def exposeProducer (env : Environment) (scope : Std.HashSet Name)
    (fuel : Nat) (e : Expr) : Option Expr := do
  let e := e.consumeMData
  let .const n us := e.getAppFn | none
  if n == ``List.replicate || n == ``List.map || n == ``List.range || n == ``List.append then
    return e
  if fuel == 0 then none else
    let b ← fieldStep env n us e.getAppArgs scope
    exposeProducer env scope (fuel-1) b

/-- Candidate generation only. Let substitution is limited to expressions
with a recognized list producer and observer, and aliases are unfolded only
under the observer. The resulting equality is checked independently. -/
private partial def exposeObservations (env : Environment) (scope : Std.HashSet Name)
    (e : Expr) (fuel : Nat := 5) : Expr :=
  let visit (e : Expr) := exposeObservations env scope e fuel
  match e with
  | .letE n t v b nd =>
    if fuel > 0 && (exposeProducer env scope 5 v).isSome &&
        (b.getUsedConstants.any fun n => n == ``List.length || n == ``List.isEmpty) then
      exposeObservations env scope (b.instantiate1 v) (fuel-1)
    else .letE n t (visit v) (visit b) nd
  | .app .. =>
    let args := e.getAppArgs.map visit
    let f := e.getAppFn
    if let .const n _ := f then
      if args.size == 2 && (n == ``List.length || n == ``List.isEmpty) then
        if let some p := exposeProducer env scope 5 args[1]! then
          mkAppN f (args.set! 1 p)
        else mkAppN f args
      else mkAppN f args
    else mkAppN (visit f) args
  | .lam n t b bi => .lam n t (visit b) bi
  | .mdata d b => .mdata d (visit b)
  | .proj n i b => .proj n i (visit b)
  | _ => e

private def observer (n : Name) : Bool := n == ``List.length || n == ``List.isEmpty

/-- Reduce a projection of a known constructor, exposing only the scrutinee
through safe local definitions. This is a candidate-producing, bounded
transformation; dependent projections are subject to the final kernel check. -/
private partial def selectField (env : Environment) (scope : Std.HashSet Name)
    (fuel : Nat) (ty : Name) (i : Nat) (e : Expr) : Option Expr := do
  let e := e.consumeMData
  if fuel == 0 then none else
    match e with
    | .letE _ _ v b _ => selectField env scope (fuel-1) ty i (b.instantiate1 v)
    | .proj t j b =>
      let v ← selectField env scope (fuel-1) t j b
      selectField env scope (fuel-1) ty i v
    | _ =>
      let .const n us := e.getAppFn | none
      let args := e.getAppArgs
      if let some (.ctorInfo c) := env.find? n then
        if c.induct == ty && i < c.numFields && args.size == c.numParams+c.numFields then
          return args[c.numParams+i]!
      if let some p := env.getProjectionFnInfo? n then
        if args.size == p.numParams+1 then
          if let some (.ctorInfo c) := env.find? p.ctorName then
            let v ← selectField env scope (fuel-1) c.induct p.i args[p.numParams]!
            return ← selectField env scope (fuel-1) ty i v
      let b ← fieldStep env n us args scope
      selectField env scope (fuel-1) ty i b

/-- Inline only first-party observer-reaching calls and reduce their known
argument projections. Non-observer callees remain opaque to this pass.
Bound both the expansion depth and the total number of visited nodes. -/
private partial def specializeCalls (env : Environment) (scope : Std.HashSet Name)
    (fuel : Nat) (e : Expr) : StateM Nat Expr := do
  let remaining ← get
  if remaining == 0 then return e
  set (remaining-1)
  let visit := specializeCalls env scope fuel
  let descend := specializeCalls env scope (fuel-1)
  match e with
  | .letE n t v b nd =>
    if fuel > 0 && (scopedRefs env scope 3 b).any observer then
      descend (b.instantiate1 v)
    else return .letE n t (← visit v) (← visit b) nd
  | .proj ty i b =>
    if fuel > 0 then
      if let some r := selectField env scope fuel ty i b then return ← descend r
    return .proj ty i (← visit b)
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if let .const n us := f then
      if fuel > 0 then
        if let some p := env.getProjectionFnInfo? n then
          if args.size == p.numParams+1 then
            if let some (.ctorInfo c) := env.find? p.ctorName then
              if let some r := selectField env scope fuel c.induct p.i args[p.numParams]! then
                return ← descend r
        if let some b := fieldStep env n us args scope then
          if (scopedRefs env scope 3 b).any observer then
            return ← descend b
      return mkAppN f (← args.mapM visit)
    else return mkAppN (← visit f) (← args.mapM visit)
  | .lam n t b bi => return .lam n t (← visit b) bi
  | .mdata d b => return .mdata d (← visit b)
  | _ => return e

/-- Reuse Lean's existing list theorems rather than a bespoke proof engine.
The full equality is checked by the kernel; a candidate is not an accepted
source or machine rewrite. -/
private def checkObservation (env : Environment) (scope : Std.HashSet Name)
    (c : DefinitionVal) : MetaM Json := do
  unless (scopedRefs env scope 5 c.value).any observer do
    return Json.null
  let (specialized, remaining) := (specializeCalls env scope 8 c.value).run 20000
  if remaining == 0 then return Json.null
  let expanded := exposeObservations env scope specialized
  let mut thms : SimpTheorems := {}
  for n in #[``List.length_replicate, ``List.length_map, ``List.length_range,
      ``List.length_append, ``List.isEmpty_replicate, ``List.isEmpty_map] do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext (config := { zeta := false, zetaUnused := false, maxSteps := 20000 })
    (simpTheorems := #[thms])
  let (r, _) ← simp expanded ctx
  if r.proof?.isNone || r.expr == expanded then return Json.null
  let lhs := mkConst c.name (c.levelParams.map Level.param)
  let type ← mkEq lhs r.expr
  let proof ← r.getProof
  let name := `_demandProbe.observe
  if env.contains name then throwError "observation probe name already exists"
  let .ok _ := env.addDeclCore 2000000 4096 (.thmDecl {
    name, levelParams := c.levelParams, type, value := proof }) none
    | throwError "kernel rejected observation equality"
  return Json.mkObj [("status", toJson "kernel-checked"), ("value", toJson (← ppExpr r.expr).pretty)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def discoverDemand (modules : Array Name) (targets : Array Name := modules) : CommandElabM Unit := do
  let env ← getEnv
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError m!"Missing imported inspection module: {m}"
  for m in targets do
    unless modules.contains m do throwError m!"Demand target outside scope: {m}"
  let names := (catalog modules env).qsort Name.lt
  if names.isEmpty then throwError "No visible first-party declarations found"
  let mut scope : Std.HashSet Name := {}
  for n in names do scope := scope.insert n
  let mut rows := #[]
  for n in names do
    unless internal targets env n do continue
    let some (.defnInfo d) := env.find? n | continue
    unless d.safety == .safe do continue
    let fs := inspectDemand env scope d.value
    let (v, count) := sinkLets d.value
    let (fields, interesting) ← liftTermElabM do fieldDemandReport env scope d
    if fs.isEmpty && count == 0 && !interesting then continue
    let observation ← liftTermElabM do
      try checkObservation env scope d
      catch ex => return Json.mkObj [("status", toJson "not-verified"),
        ("reason", toJson (← ex.toMessageData.toString))]
    let proposal ← if count == 0 then pure Json.null else liftTermElabM do
      try checkSink d v
      catch ex => return Json.mkObj [("status", toJson "not-verified"),
        ("reason", toJson (← ex.toMessageData.toString))]
    let some m := owner env n | throwError m!"Missing owner: {n}"
    rows := rows.push (Json.mkObj [("name", toJson n.toString), ("module", toJson m.toString),
      ("findings", toJson fs), ("sunkLets", toJson count), ("proposal", proposal), ("fieldDemand", fields), ("observationProposal", observation)])
  IO.println (Json.mkObj [("kind", toJson "demand-report"), ("advisory", toJson true),
    ("modules", toJson (modules.map Name.toString)), ("targets", toJson (targets.map Name.toString)),
    ("visibleDeclarations", toJson names.size),
    ("candidateDeclarations", toJson rows.size)]).compress
  for row in rows do IO.println row.compress

end GIRInspect
