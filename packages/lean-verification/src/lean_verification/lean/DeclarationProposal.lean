import AntiUnify
open Lean Meta
namespace LeanVerification.AntiUnify

/-- Adapt declarations to the existing same-context anti-unifier. No new
anti-unification algorithm or complexity metric is introduced here. -/
def proposeDeclarations (group : Array Name) : MetaM Json := do
  let env ← getEnv
  let bodies ← group.mapM fun n => do
    let some c := env.find? n | throwError "missing declaration {n}"
    unless c.levelParams.isEmpty do throwError "universe-polymorphic declaration"
    match c with
    | .defnInfo d =>
      unless d.safety == .safe do throwError "unsafe definition"
      pure d.value
    | .thmInfo d => pure d.value
    | _ => throwError "unsupported declaration kind"
  if bodies.size < 2 then throwError "need at least two declarations"
  lambdaTelescope bodies[0]! fun xs _ => do
    let terms := bodies.map fun body => body.beta xs
    -- Check each opened body against its own declaration applied to the same
    -- telescope. Incompatible binders are rejected, not silently coerced.
    for i in [:group.size] do
      let original := mkAppN (Lean.mkConst group[i]!) xs
      check original
      check terms[i]!
      unless ← isDefEq (← inferType original) (← inferType terms[i]!) do
        throwError "incompatible declaration telescope"
    let ⟨value, type, args, captures⟩ ← propose terms
    if (type.getUsedConstants ++ value.getUsedConstants).any group.contains then
      throwError "shared declaration depends on an original"
    let candidate := `_consolidationProbe.shared
    if env.contains candidate then throwError "probe name already exists"
    let decl : Declaration ← if ← isProp type then
      pure (.thmDecl { name := candidate, levelParams := [], type, value })
    else
      pure (.defnDecl { name := candidate, levelParams := [], type, value, hints := .abbrev, safety := .safe })
    let .ok checked := env.addDeclCore 2000000 4096 decl none
      | throwError "kernel rejected shared declaration"
    let mut scratch := checked
    let mut wrappers : Array String := #[]
    for i in [:group.size] do
      let wrapper ← mkLambdaFVars xs (mkAppN (Lean.mkConst candidate) args[i]!)
      if wrapper.getUsedConstants.any group.contains then
        throwError "replacement depends on an original"
      let lhs := Lean.mkConst group[i]!
      let eqType ← withEnv scratch do mkEq lhs wrapper
      let proof ← mkEqRefl lhs
      let name := Name.num `_consolidationProbe.specialization i
      if scratch.contains name then throwError "probe name already exists"
      let .ok next := scratch.addDeclCore 2000000 4096 (.thmDecl {
        name, levelParams := [], type := eqType, value := proof }) none
        | throwError "kernel rejected specialization of {group[i]!}"
      scratch := next
      -- Pretty-print using the scratch environment so the helper is resolved.
      let rendered ← withEnv scratch do ppExpr wrapper
      wrappers := wrappers.push rendered.pretty
    return Json.mkObj [
      ("status", toJson "kernel-checked"), ("helper", toJson candidate.toString),
      ("type", toJson (← ppExpr type).pretty), ("value", toJson (← ppExpr value).pretty),
      ("captures", toJson captures), ("wrappers", toJson wrappers)]

end LeanVerification.AntiUnify
