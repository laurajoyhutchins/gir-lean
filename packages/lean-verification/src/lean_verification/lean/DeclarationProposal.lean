import AntiUnify
open Lean Meta
namespace LeanVerification.AntiUnify

/-- Check transitive references to originals before suggesting replacement.
Older modules cannot import later ones; stop there. Exhaustion fails closed. -/
private def independent (env : Environment) (group : Array Name) (es : Array Expr) : Bool := Id.run do
  let cutoff := group.foldl (fun a n => min a ((env.getModuleIdxFor? n).map (·.toNat) |>.getD 0)) (env.header.moduleNames.size)
  let mut pending := es.foldl (fun acc e => acc ++ e.getUsedConstants) #[]
  let mut seen : Std.HashSet Name := {}
  for _ in [:100000] do
    if pending.isEmpty then return true
    let n := pending.back!
    pending := pending.pop
    if group.contains n then return false
    if seen.contains n then continue
    seen := seen.insert n
    if ((env.getModuleIdxFor? n).map (·.toNat) |>.getD cutoff) < cutoff then continue
    let some c := env.find? n | return false
    pending := pending ++ c.type.getUsedConstants
    if let some v := c.value? true then pending := pending ++ v.getUsedConstants
    if let .recInfo r := c then
      for rule in r.rules do
        pending := pending.push rule.ctor ++ rule.rhs.getUsedConstants
  return false

/-- Source plans describe checked expressions, not a placement decision.
Module reachability and source ordering are validated separately. -/
private def sourceHelper? (env : Environment) (group : Array Name) : Option Name := do
  let first := group[0]!
  unless first.isStr do none
  if !group.all (fun n => n.isStr && (env.getModuleIdxFor? n).isSome &&
      (env.find? n).any (fun c => match c with
        | .defnInfo d => d.safety == .safe && d.levelParams.isEmpty
        | _ => false)) then none else
    let helper := Name.str first.getPrefix ("consolidated_" ++ first.getString!)
    if env.contains helper then none else some helper

/-- A checked core expression may still mention implementation details that
cannot be reliably written as a source-level helper or wrapper. -/
private def sourceConstant (env : Environment) (n : Name) : Bool :=
  !n.isInternalDetail && !n.hasMacroScopes && !isAuxRecursor env n &&
    !isNoConfusion env n && !isMatcherCore env n

/-- Module owners of the actual elaborated helper's direct constant references.
Fail closed on private, internal or unowned references. -/
private def sourceRequirements (env : Environment) (es : Array Expr) : Option (Array Json) := do
  let mut refs : Std.HashSet Name := {}
  for e in es do
    for n in e.getUsedConstants do
      refs := refs.insert n
  let mut result := #[]
  for n in refs.toArray.qsort Name.lt do
    unless sourceConstant env n do return ← none
    let idx ← env.getModuleIdxFor? n
    let owner ← env.header.moduleNames[idx.toNat]?
    result := result.push (Json.mkObj [("name", toJson n.toString), ("module", toJson owner.toString)])
  return result

/-- Adapt declarations to the existing typed anti-unifier. Universe names
are aligned by position, and each wrapper is checked at its original type. -/
def proposeDeclarations (group : Array Name) : MetaM Json := do
  let env ← getEnv
  if group.size < 2 then throwError "need at least two declarations"
  let some first := env.find? group[0]! | throwError "missing declaration"
  let levels := first.levelParams
  let us := levels.map Level.param
  let bodies ← group.mapM fun n => do
    let some c := env.find? n | throwError "missing declaration {n}"
    unless c.levelParams.length == levels.length do throwError "incompatible universe arity"
    let body ← match c with
      | .defnInfo d =>
        unless d.safety == .safe do throwError "unsafe definition"
        pure d.value
      | .thmInfo d => pure d.value
      | _ => throwError "unsupported declaration kind"
    return body.instantiateLevelParams c.levelParams us
  lambdaTelescope bodies[0]! fun xs _ => do
    let terms := bodies.map fun body => body.beta xs
    for i in [:group.size] do
      let original := mkAppN (Lean.mkConst group[i]! us) xs
      check original
      check terms[i]!
      unless ← isDefEq (← inferType original) (← inferType terms[i]!) do
        throwError "incompatible declaration telescope"
    let ⟨value, type, args, captures⟩ ← propose terms levels
    unless independent env group #[type,value] do
      throwError "shared declaration depends on an original or dependency budget exhausted"
    let helper := if ← isProp type then none else sourceHelper? env group
    let candidate := helper.getD `_consolidationProbe.shared
    if env.contains candidate then throwError "probe name already exists"
    let decl : Declaration ← if ← isProp type then
      pure (.thmDecl { name := candidate, levelParams := levels, type, value })
    else
      pure (.defnDecl { name := candidate, levelParams := levels, type, value, hints := .abbrev, safety := .safe })
    let .ok checked := env.addDeclCore 2000000 4096 decl none
      | throwError "kernel rejected shared declaration"
    let mut scratch := checked
    let mut wrappers : Array String := #[]
    let mut sourceMembers : Array Json := #[]
    for i in [:group.size] do
      let wrapper ← mkLambdaFVars xs (mkAppN (Lean.mkConst candidate us) args[i]!)
      unless independent checked group #[wrapper] do
        throwError "replacement depends on an original or dependency budget exhausted"
      let some original := env.find? group[i]! | throwError "missing original"
      let replacementName := Name.num `_consolidationProbe.replacement i
      if scratch.contains replacementName then throwError "probe name already exists"
      let replacementType := original.type.instantiateLevelParams original.levelParams us
      let replacement : Declaration ← match original with
        | .thmInfo _ => pure (.thmDecl {
            name := replacementName, levelParams := levels, type := replacementType, value := wrapper })
        | .defnInfo _ => pure (.defnDecl {
            name := replacementName, levelParams := levels, type := replacementType, value := wrapper,
            hints := .abbrev, safety := .safe })
        | _ => throwError "unsupported replacement kind"
      let .ok next := scratch.addDeclCore 2000000 4096 replacement none
        | throwError "kernel rejected replacement at original type"
      let originalAxioms ← Lean.collectAxioms group[i]!
      let replacementAxioms ← withEnv next do Lean.collectAxioms replacementName
      unless replacementAxioms.all originalAxioms.contains do
        throwError "replacement adds axiom dependencies"
      scratch := next
      let lhs := Lean.mkConst group[i]! us
      let eqType ← withEnv scratch do mkEq lhs wrapper
      let proof ← mkEqRefl lhs
      let name := Name.num `_consolidationProbe.specialization i
      if scratch.contains name then throwError "probe name already exists"
      let .ok next := scratch.addDeclCore 2000000 4096 (.thmDecl {
        name, levelParams := levels, type := eqType, value := proof }) none
        | throwError "kernel rejected specialization of {group[i]!}"
      scratch := next
      let rendered ← withEnv scratch do ppExpr wrapper
      wrappers := wrappers.push rendered.pretty
      if helper.isSome then
        let member ← withEnv scratch do
          lambdaTelescope bodies[i]! fun ys _ => do
            unless ys.size == xs.size do return Json.null
            let binderNames ← ys.mapM fun y => return (← y.fvarId!.getDecl).userName
            unless binderNames.all (fun n => n.isStr && n.getPrefix.isAnonymous &&
                !n.isInternalDetail && !n.hasMacroScopes) do return Json.null
            let params := binderNames.map Name.toString
            let expr := (mkAppN (Lean.mkConst candidate us) args[i]!).replaceFVars xs ys
            unless expr.getUsedConstants.all (fun n => n == candidate || sourceConstant env n) do
              return Json.null
            let body ← withOptions (fun o => o.setBool `pp.fullNames true) (ppExpr expr)
            return Json.mkObj [("name", toJson group[i]!.toString),
              ("parameters", toJson params), ("body", toJson body.pretty)]
        sourceMembers := sourceMembers.push member
    let requirements := sourceRequirements env #[type, value]
    let sourcePlan ← if helper.isSome && requirements.isSome && sourceMembers.all (· != Json.null) then do
      let renderedType ← withOptions (fun o => o.setBool `pp.fullNames true) (ppExpr type)
      let renderedValue ← withOptions (fun o => o.setBool `pp.fullNames true) (ppExpr value)
      pure <| Json.mkObj [("helper", toJson candidate.toString),
        ("type", toJson renderedType.pretty), ("value", toJson renderedValue.pretty),
        ("members", toJson sourceMembers), ("requirements", toJson requirements.get!)]
      else pure Json.null
    return Json.mkObj [
      ("status", toJson "kernel-checked"), ("helper", toJson candidate.toString),
      ("type", toJson (← ppExpr type).pretty), ("value", toJson (← ppExpr value).pretty),
      ("universeParameters", toJson (levels.map Name.toString)),
      ("captures", toJson captures), ("wrappers", toJson wrappers), ("sourcePlan", sourcePlan)]

end LeanVerification.AntiUnify
