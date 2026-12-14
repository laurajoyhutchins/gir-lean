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

/-! Restricted typed anti-unification of the existing shape groups.
Only varying monomorphic constants become parameters. The actual proposed
definition and all specialization equalities are checked in a disposable kernel
environment. This is not source rewrite qualification. -/
private def shapeSlot (i : Nat) : Name := Name.num (Name.str .anonymous "_consolidationSlot") i

private def typedView (localNames : Std.HashSet Name) (c : ConstantInfo) : MetaM (Expr × Expr × Array Name) := do
  let .defnInfo d := c | throwError "not a definition"
  unless d.levelParams.isEmpty && d.safety == .safe do
    throwError "requires a safe monomorphic definition"
  let action : StateM ConsolidationRenaming (Expr × Expr) := do
    let t ← consolidationNormalize localNames true d.type
    let v ← consolidationNormalize localNames true d.value
    return (t, v)
  let ((t,v), slots) := action.run {}
  let names := (List.range slots.size).toArray.map fun i =>
    (slots.toArray.find? fun p => p.2 == shapeSlot i).get!.1
  return (t,v,names)

private partial def abstractSlots (types : Array Expr) (i : Nat) (xs : Array Expr)
    (k : Array Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
  if h : i < types.size then
    Meta.withLocalDeclD (Name.num `parameter i) types[i] fun x =>
      abstractSlots types (i+1) (xs.push x) k
  else k xs

private def kernelAccepts (env : Environment) (decl : Declaration) : MetaM Environment := do
  match env.addDeclCore 2000000 4096 decl none with
  | .ok next => return next
  | .error _ => throwError "kernel rejected proposed declaration or specialization"

private def typedProposal (localNames : Std.HashSet Name) (group : Array Name) : MetaM Json := do
  let env ← getEnv
  let views ← group.mapM fun n => do
    let some c := env.find? n | throwError "missing candidate"
    typedView localNames c
  let (t,v,first) := views[0]!
  unless views.all (fun (a,b,ns) => a == t && b == v && ns.size == first.size) do
    throwError "incompatible shapes"
  let mut varying : Array Nat := #[]
  let mut types : Array Expr := #[]
  for i in [:first.size] do
    if views.any (fun (_,_,ns) => ns[i]! != first[i]!) then
      let some c := env.find? first[i]! | throwError "missing slot constant"
      unless c.levelParams.isEmpty do throwError "polymorphic varying slot"
      for (_,_,ns) in views do
        let some other := env.find? ns[i]! | throwError "missing slot constant"
        unless other.levelParams.isEmpty && other.type == c.type do
          throwError "varying slot types differ"
      varying := varying.push i
      types := types.push c.type
  if varying.isEmpty then throwError "no varying slots"
  let mut varyingNames : Std.HashSet Name := {}
  for (_,_,ns) in views do
    for i in varying do varyingNames := varyingNames.insert ns[i]!
  for typ in types do
    if typ.getUsedConstants.any varyingNames.contains then
      throwError "dependent varying slot types"
  let (commonType, commonValue) ← abstractSlots types 0 #[] fun xs => do
    let replaceSlot (e : Expr) : Option Expr := match e with
      | .const n us =>
        match n with
        | .num (.str .anonymous "_consolidationSlot") i =>
          if let some j := varying.toList.idxOf? i then some xs[j]!
          else some (.const first[i]! us)
        | _ => none
      | _ => none
    let typ := t.replace replaceSlot
    let value := v.replace replaceSlot
    return (← Meta.mkForallFVars xs typ, ← Meta.mkLambdaFVars xs value)
  let candidate := `_consolidationProbe.shared
  if env.contains candidate then throwError "probe name already exists"
  let checked ← kernelAccepts env (.defnDecl {
    name := candidate, levelParams := [], type := commonType, value := commonValue,
    hints := .abbrev, safety := .safe })
  let mut verificationEnv := checked
  let mut wrapperNodes := 0
  for j in [:group.size] do
    let (_,_,ns) := views[j]!
    let args := varying.map fun i => mkConst ns[i]!
    let lhs := mkConst group[j]!
    let rhs := mkAppN commonValue args
    wrapperNodes := wrapperNodes + (mkAppN (mkConst candidate) args).sizeWithoutSharing
    let eqType ← Meta.mkEq lhs rhs
    let proof ← Meta.mkEqRefl lhs
    let n := Name.num `_consolidationProbe.specialization j
    if verificationEnv.contains n then throwError "probe name already exists"
    verificationEnv ← kernelAccepts verificationEnv (.thmDecl {
      name := n, levelParams := [], type := eqType, value := proof })
  let typ ← Meta.ppExpr commonType
  let value ← Meta.ppExpr commonValue
  let originalNodes := views.foldl (fun acc row => acc + row.2.1.sizeWithoutSharing) 0
  let sharedNodes := commonValue.sizeWithoutSharing
  return Json.mkObj [
    ("status", toJson "kernel-checked"), ("type", toJson typ.pretty),
    ("value", toJson value.pretty),
    ("parameters", toJson (varying.map fun i => first[i]!.toString)),
    ("specializations", toJson (views.map fun (row : Expr × Expr × Array Name) => varying.map fun i => row.2.2[i]!.toString)),
    ("originalBodyNodes", toJson originalNodes),
    ("sharedBodyNodes", toJson sharedNodes),
    ("wrapperBodyNodes", toJson wrapperNodes),
    ("estimatedBodyNodeSavings", toJson (Int.ofNat originalNodes - Int.ofNat (sharedNodes + wrapperNodes)))]

private def emitConsolidation (env : Environment) (incoming : Std.HashMap Name Nat)
    (category : String) (groups : Array (Array Name)) (localNames : Std.HashSet Name)
    (typed : Bool) : CommandElabM Unit := do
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
    let proposal ← if typed && category == "local-constant-shape" then
      liftTermElabM do
        try typedProposal localNames group
        catch ex => return Json.mkObj [
          ("status", toJson "not-verified"), ("reason", toJson (← ex.toMessageData.toString))]
      else pure Json.null
    IO.println (Json.mkObj [
      ("kind", toJson category), ("members", toJson members), ("proposal", proposal)]).compress

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def discoverConsolidation (modules : Array Name) (typed : Bool := false) : CommandElabM Unit := do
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
    ("advisory", toJson true), ("typed", toJson typed),
    ("modules", toJson (modules.map Name.toString)),
    ("visibleDeclarations", toJson names.size),
    ("eligibleDeclarations", toJson eligible),
    ("exactGroups", toJson exactGroups.size),
    ("shapeGroups", toJson shapeGroups.size)]).compress
  emitConsolidation env incoming "structural-match" exactGroups localNames typed
  emitConsolidation env incoming "local-constant-shape" shapeGroups localNames typed

end GIRInspect
