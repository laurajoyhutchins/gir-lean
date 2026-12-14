/-! Appended to the shared environment inspector only for advisory discovery.
Keys are normalized elaborated terms, never pretty-printed source or a proof
of substitutability. Shape matches intentionally abstract local constants. -/
namespace GIRInspect

private abbrev ConsolidationRenaming := Std.HashMap Name Name
private abbrev ConsolidationKey := Nat × Expr × Option Expr

private partial def consolidationNormalize (localNames : Std.HashSet Name)
    (abstractLocal : Bool) (e : Expr) : StateM ConsolidationRenaming Expr := do
  let norm := consolidationNormalize localNames abstractLocal
  match e with
  | .app f a => return .app (← norm f) (← norm a)
  | .lam _ t b bi => return .lam .anonymous (← norm t) (← norm b) bi
  | .forallE _ t b bi => return .forallE .anonymous (← norm t) (← norm b) bi
  | .letE _ t v b nd => return .letE .anonymous (← norm t) (← norm v) (← norm b) nd
  | .mdata _ b => norm b
  | .proj n i b => return .proj n i (← norm b)
  | .const n us =>
    if abstractLocal && localNames.contains n then
      let slots ← get
      match slots.get? n with
      | some replacement => return .const replacement us
      | none =>
        let replacement := Name.num (Name.str .anonymous "_consolidationSlot") slots.size
        set (slots.insert n replacement)
        return .const replacement us
    else
      return e
  | _ => return e

private def consolidationKey (localNames : Std.HashSet Name) (shape : Bool)
    (c : ConstantInfo) (body : Option Expr) : ConsolidationKey := Id.run do
  let params := c.levelParams
  let levels := (List.range params.length).map fun i =>
    Level.param (Name.num (Name.str .anonymous "_consolidationLevel") i)
  let prepare (e : Expr) := e.instantiateLevelParams params levels
  let action : StateM ConsolidationRenaming (Expr × Option Expr) := do
    let t ← consolidationNormalize localNames shape (prepare c.type)
    let v ← match body with
      | none => pure none
      | some e => some <$> consolidationNormalize localNames shape (prepare e)
    return (t, v)
  let ((t, v), _) := action.run {}
  return (params.length, t, v)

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
    let proposal ← if propose && category == "local-constant-shape" then
      liftTermElabM do
        try LeanVerification.AntiUnify.proposeDeclarations group
        catch ex => return Json.mkObj [
          ("status", toJson "not-verified"), ("reason", toJson (← ex.toMessageData.toString))]
      else pure Json.null
    IO.println (Json.mkObj [
      ("kind", toJson category), ("members", toJson members), ("proposal", proposal)]).compress

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def discoverConsolidation (modules : Array Name) (propose : Bool := false) : CommandElabM Unit := do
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
  let mut incoming : Std.HashMap Name Nat := {}
  let mut eligible := 0
  for n in names do
    let some c := env.find? n | throwError m!"Missing declaration: {n}"
    let mut seen : Std.HashSet Name := {}
    for d in refs c do
      if d != n && localNames.contains d && !seen.contains d then
        seen := seen.insert d
        incoming := incoming.insert d (((incoming.get? d).getD 0) + 1)
    let body ← match c with
      | .thmInfo _ => pure none
      | .defnInfo v => pure (some v.value)
      | _ => continue
    eligible := eligible + 1
    let key := consolidationKey localNames false c body
    exact := insertConsolidation exact key n
    exactKeys := exactKeys.insert n key
    let shape := consolidationKey localNames true c body
    shapes := insertConsolidation shapes shape n
  let exactGroups := exact.toArray.map Prod.snd |>.filter (fun g => g.size > 1)
  -- Do not duplicate an exact group in the weaker report.
  let shapeGroups := shapes.toArray.map Prod.snd |>.filter (fun g =>
    g.size > 1 && g.any (fun n => exactKeys.get? n != exactKeys.get? g[0]!))
  IO.println (Json.mkObj [
    ("kind", toJson "consolidation-report"),
    ("advisory", toJson true), ("propose", toJson propose),
    ("modules", toJson (modules.map Name.toString)),
    ("visibleDeclarations", toJson names.size),
    ("eligibleDeclarations", toJson eligible),
    ("exactGroups", toJson exactGroups.size),
    ("shapeGroups", toJson shapeGroups.size)]).compress
  emitConsolidation env incoming "structural-match" exactGroups propose
  emitConsolidation env incoming "local-constant-shape" shapeGroups propose

end GIRInspect
