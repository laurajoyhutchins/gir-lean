/-! Exact-match reuse candidates. The source migration remains advisory. -/
namespace GIRInspect
open Lean Meta

private def exactReusable (env : Environment) (c : ConstantInfo) (sourceBacked := false) : Bool :=
  !(if sourceBacked then privateToUserName c.name else c.name).isInternalDetail && !isAuxRecursor env c.name &&
  !isNoConfusion env c.name && !isMatcherCore env c.name &&
  !(env.getProjectionFnInfo? c.name).isSome &&
  match c with
  | .defnInfo d => d.safety == .safe
  | .thmInfo _ => true
  | _ => false

/-- Only propose reuse across ordered imported modules. The earlier module
cannot depend on a later one; same-module source order needs more evidence. -/
private def proposeExact (group : Array Name) : MetaM Json := do
  if group.any isPrivateName then
    throwError "private source reuse requires visibility and source ordering evidence"
  let env ← getEnv
  let ordered := group.qsort fun a b =>
    let ia := (env.getModuleIdxFor? a).map (·.toNat) |>.getD 0
    let ib := (env.getModuleIdxFor? b).map (·.toNat) |>.getD 0
    ia < ib || (ia == ib && Name.lt a b)
  let some canonical := ordered.find? fun n => (env.find? n).any (fun c => exactReusable env c)
    | throwError "no public safe representative"
  let some c := env.find? canonical | throwError "missing representative"
  let some ci := env.getModuleIdxFor? canonical | throwError "missing representative owner"
  let axioms ← Lean.collectAxioms canonical
  let mut rows : Array Json := #[]
  for target in ordered do
    if target == canonical then continue
    let row ← try
      let some t := env.find? target | throwError "missing declaration"
      let some ti := env.getModuleIdxFor? target | throwError "missing declaration owner"
      unless ci.toNat < ti.toNat do throwError "same-module or backwards reuse needs source ordering evidence"
      unless exactReusable env t && declarationKind c == declarationKind t &&
          c.levelParams.length == t.levelParams.length do throwError "incompatible declaration kind or universe arity"
      let targetAxioms ← Lean.collectAxioms target
      unless axioms.all targetAxioms.contains do throwError "representative adds axiom dependencies"
      let levels := t.levelParams.map Level.param
      let rhs := Lean.mkConst canonical levels
      let probe := `_consolidationProbe.exactReuse
      if env.contains probe then throwError "probe name already exists"
      let decl : Declaration ← match t with
        | .thmInfo _ => pure (.thmDecl {name := probe, levelParams := t.levelParams, type := t.type, value := rhs})
        | .defnInfo _ => do
          let lhs := Lean.mkConst target levels
          let type ← mkEq lhs rhs
          let value ← mkEqRefl lhs
          pure (.thmDecl {name := probe, levelParams := t.levelParams, type, value})
        | _ => throwError "unsupported declaration kind"
      let .ok _ := env.addDeclCore 2000000 4096 decl none
        | throwError "kernel rejected reuse"
      pure <| Json.mkObj [("target", toJson target.toString), ("status", toJson "kernel-checked"),
        ("replacement", toJson canonical.toString)]
    catch ex => pure <| Json.mkObj [("target", toJson target.toString), ("status", toJson "not-verified"),
      ("reason", toJson (← ex.toMessageData.toString))]
    rows := rows.push row
  return Json.mkObj [("kind", toJson "exact-reuse"), ("representative", toJson canonical.toString),
    ("replacements", toJson rows)]
end GIRInspect

/-! Appended to the shared environment inspector only for advisory discovery.
Keys are normalized elaborated terms, never pretty-printed source or a proof
of substitutability. Shape matches intentionally abstract local constants. -/
namespace GIRInspect

private abbrev ConsolidationKey := Nat × Expr × Option Expr

private def insertConsolidation (groups : Std.HashMap ConsolidationKey (Array Name))
    (key : ConsolidationKey) (name : Name) : Std.HashMap ConsolidationKey (Array Name) :=
  groups.insert key ((groups.get? key).getD #[] |>.push name)

private def emitConsolidation (env : Environment) (incoming : Std.HashMap Name Nat)
    (category : String) (groups : Array (Array Name)) (propose : Bool) : CommandElabM Unit := do
  for group in groups.qsort (fun a b => Name.lt a[0]! b[0]!) do
    let mut members : Array Json := #[]
    for name in group do
      let some c := env.find? name | throwError m!"Missing declaration: {name}"
      let some m := owner env name | throwError m!"Missing module owner: {name}"
      members := members.push (Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson m.toString),
        ("kind", toJson (declarationKind c)),
        ("privateName", toJson (name.toString.startsWith "_private.")),
        ("directUsersInScope", toJson ((incoming.get? name).getD 0))])
    let proposal ← if propose then
      liftTermElabM do
        try
          if category == "structural-match" then proposeExact group
          else LeanVerification.AntiUnify.proposeDeclarations group
        catch ex => return Json.mkObj [
          ("status", toJson "not-verified"), ("reason", toJson (← ex.toMessageData.toString))]
      else pure Json.null
    IO.println (Json.mkObj [
      ("kind", toJson category), ("members", toJson members), ("proposal", proposal)]).compress

/-- Direct imports from the actual imported environment, including external
packages. Module index order alone is not visibility evidence. -/
private def placementImports (env : Environment) : Json :=
  if env.header.moduleData.size != env.header.moduleNames.size then Json.null else
  Json.mkObj (env.header.moduleNames.toList.zipIdx.map fun (n, i) =>
    (n.toString, toJson (env.header.moduleData[i]?.map
      (fun d => d.imports.map (fun imp => imp.module.toString)) |>.getD #[])))

/-- Read historical selection data without interpolating declaration names into
Lean source. Names are resolved against the actual imported catalog below. -/
private def readIndexedSelection : CommandElabM (Std.HashMap String Nat) := do
  let some path ← IO.getEnv "LEAN_VERIFICATION_CANDIDATES"
    | throwError "Missing indexed candidate selection"
  let raw ← IO.FS.readFile path
  let .ok rows := (Json.parse raw).bind (fromJson? (α := Array (String × Nat)))
    | throwError "Invalid indexed candidate selection"
  let mut result : Std.HashMap String Nat := {}
  for (name, users) in rows do
    if result.contains name then throwError "Duplicate indexed candidate"
    result := result.insert name users
  return result

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def discoverConsolidation (modules : Array Name) (propose : Bool := false)
    (indexed : Bool := false) (sourceBacked : Bool := false) : CommandElabM Unit := do
  if indexed && sourceBacked then throwError "source-backed discovery requires the full live catalog"
  let env ← getEnv
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError m!"Missing imported inspection module: {m}"
  let names := (catalog modules env).qsort Name.lt
  if names.isEmpty then
    throwError "No visible first-party declarations found"
  let mut localNames : Std.HashSet Name := {}
  for n in names do
    localNames := localNames.insert n
  let mut exact : Std.HashMap ConsolidationKey (Array Name) := {}
  let mut shapes : Std.HashMap ConsolidationKey (Array Name) := {}
  let mut exactKeys : Std.HashMap Name ConsolidationKey := {}
  let mut shapeKeys : Std.HashMap Name ConsolidationKey := {}
  let mut clusters : Std.HashMap LeanVerification.AntiUnify.ClusterKey (Array Name) := {}
  let mut incoming : Std.HashMap Name Nat := {}
  let selection ← if indexed then readIndexedSelection else pure {}
  let scanNames := if indexed then names.filter (fun n => selection.contains n.toString) else names
  if indexed && scanNames.size != selection.size then
    throwError "Indexed selection does not resolve uniquely in imported modules"
  let mut eligible := 0
  let mut privateEligible := 0
  let mut resolved : Std.HashSet String := {}
  for n in scanNames do
    let some c := env.find? n | throwError m!"Missing declaration: {n}"
    if indexed then
      if resolved.contains n.toString then throwError "Ambiguous indexed candidate name"
      resolved := resolved.insert n.toString
      incoming := incoming.insert n ((selection.get? n.toString).getD 0)
    else
      for d in refs c do
        if d != n && localNames.contains d then
          incoming := incoming.insert d (((incoming.get? d).getD 0) + 1)
    unless exactReusable env c sourceBacked do continue
    -- Direct range evidence, not the inherited recursor/no-confusion fallback.
    if sourceBacked && !(← findDeclarationRangesCore? n).isSome then continue
    let body ← match c with
      | .thmInfo _ => pure none
      | .defnInfo v => pure (some v.value)
      | _ => continue
    eligible := eligible + 1
    if isPrivateName n then privateEligible := privateEligible + 1
    let key := normalizedExpressions c body localNames false
    exact := insertConsolidation exact key n
    exactKeys := exactKeys.insert n key
    let shape := normalizedExpressions c body localNames true
    shapes := insertConsolidation shapes shape n
    shapeKeys := shapeKeys.insert n shape
    if let some v := c.value? true then
      if let some ck := LeanVerification.AntiUnify.clusterKey key.1 key.2.1 v then
        clusters := clusters.insert ck ((clusters.get? ck).getD #[] |>.push n)
  let exactGroups := exact.toArray.map Prod.snd |>.filter (fun g => g.size > 1)
  -- Do not duplicate an exact group in the weaker report.
  let shapeGroups := shapes.toArray.map Prod.snd |>.filter (fun g =>
    g.size > 1 && g.any (fun n => exactKeys.get? n != exactKeys.get? g[0]!))
  let buckets := clusters.toArray.map Prod.snd |>.filter (fun g => g.size > 1)
  let applicationGroups := (buckets.flatMap LeanVerification.AntiUnify.clusterWindows).filter fun g =>
    g.any (fun n => shapeKeys.get? n != shapeKeys.get? g[0]!)
  let fields := [
    ("kind", toJson "consolidation-report"),
    ("advisory", toJson true), ("propose", toJson propose),
    ("modules", toJson (modules.map Name.toString)),
    ("visibleDeclarations", toJson names.size),
    ("eligibleDeclarations", toJson eligible),
    ("exactGroups", toJson exactGroups.size),
    ("shapeGroups", toJson shapeGroups.size),
    ("applicationGroups", toJson applicationGroups.size),
    ("oversizedApplicationBuckets", toJson (buckets.filter (fun g => g.size > 8)).size),
    ("placementImports", if propose then placementImports env else Json.null)]
  let fields := if sourceBacked then fields ++ [("sourceBackedOnly", toJson true),
    ("privateEligibleDeclarations", toJson privateEligible)] else fields
  let fields := if indexed then
    fields ++ [("candidateSource", toJson "indexed-strict-type"),
      ("directUsersSource", toJson "snapshot"), ("indexedCandidates", toJson scanNames.size)]
  else fields
  IO.println (Json.mkObj fields).compress
  emitConsolidation env incoming "structural-match" exactGroups propose
  emitConsolidation env incoming "local-constant-shape" shapeGroups propose
  emitConsolidation env incoming "typed-application" applicationGroups propose

end GIRInspect
