import Lean

/-! Compare freshly compiled helper candidates to the baseline, not to
pretty-printed terms. The initial scope is one monomorphic module, with
helper and replacement bodies referencing only common imports or the helper. -/
namespace LeanVerification.Structural
open Lean

private def owner (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  env.header.moduleNames[i.toNat]?

private def localNames (env : Environment) (mod : Name) : Array Name :=
  (env.constants.fold (fun acc n _ => if owner env n == some mod then acc.push n else acc)
    (#[] : Array Name)).qsort Name.lt

private def importedRefs (before after : Environment) (mod : Name) (helper : Option Name)
    (es : Array Expr) : Bool :=
  es.all fun e => e.getUsedConstants.all fun n =>
    if helper == some n then true else
      match owner before n, owner after n with
      | some a, some b => a == b && a != mod
      | _, _ => false

private def sameUnchanged (before after : ConstantInfo) : Bool :=
  before.levelParams == after.levelParams && before.type == after.type &&
    match before, after with
    | .defnInfo a, .defnInfo b => a.value == b.value && a.safety == b.safety && a.all == b.all && (a.hints == b.hints || (a.hints.isRegular && b.hints.isRegular))
    | _, _ => before == after

private def axiomNames (env : Environment) (n : Name) : IO (Array Name) := do
  let (xs, _) ← (Lean.collectAxioms n : CoreM (Array Name)).toIO
    {fileName := "HelperRoundTrip", fileMap := default} {env}
  return xs

/-- Compare both versions in a single baseline kernel environment. `retained`
includes every changed or intermediate module required by the edited modules;
all other imported objects must resolve to the same paths. -/
private unsafe def checkReplacement (base candidate : System.FilePath) (host : Name) (helper : Option Name)
    (memberNames : Array String) (retained : Array Name) : IO Unit := do
  if (if helper.isSome then memberNames.size < 2 || memberNames.size > 8 else memberNames.size != 1) ||
      (memberNames.toList.eraseDups.length != memberNames.size) ||
      !retained.contains host ||
      retained.toList.eraseDups.length != retained.size then
    throw (IO.userError "invalid replacement bundle")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let paths ← searchPathRef.get
  let imports := (retained.qsort Name.lt).map fun n => ({module := n} : Import)
  searchPathRef.set (base :: paths)
  let before ← importModules imports {} (loadExts := true)
  searchPathRef.set (candidate :: paths)
  enableInitializersExecution
  let after ← importModules imports {} (loadExts := true)
  unless before.header.moduleNames == after.header.moduleNames &&
      (before.header.moduleData.map (·.imports)) == (after.header.moduleData.map (·.imports)) do
    throw (IO.userError "candidate changed import closure")
  for dep in before.header.moduleNames do
    searchPathRef.set (base :: paths)
    let a ← realPathNormalized (← findOLean dep)
    searchPathRef.set (candidate :: paths)
    let b ← realPathNormalized (← findOLean dep)
    if retained.contains dep then
      unless a == (← realPathNormalized (base / (dep.toString.replace "." "/" ++ ".olean"))) &&
          b == (← realPathNormalized (candidate / (dep.toString.replace "." "/" ++ ".olean"))) do
        throw (IO.userError s!"missing retained object: {dep}")
    else unless a == b do throw (IO.userError s!"candidate redirected import: {dep}")
  searchPathRef.set paths
  let available := retained.flatMap (localNames before)
  let members ← memberNames.mapM fun spelling => do
    let matching := available.filter fun n => n.toString == spelling
    unless matching.size == 1 do throw (IO.userError s!"missing or ambiguous original: {spelling}")
    return matching[0]!
  if let some h := helper then
    unless !before.contains h && owner after h == some host && !members.contains h do
      throw (IO.userError "helper owner changed")
  unless members.all (fun n => (owner before n).any retained.contains && owner before n == owner after n) do
    throw (IO.userError "helper or member owner changed")
  for mod in retained do
    let originalNames := localNames before mod
    let editedNames := localNames after mod
    let expected := match helper with
      | some h => if mod == host then (originalNames.push h).qsort Name.lt else originalNames
      | none => originalNames
    unless editedNames == expected do
      throw (IO.userError s!"candidate changed declaration inventory: {mod}")
    for n in originalNames do
      unless members.contains n do
        let some a := before.find? n | throw (IO.userError "missing baseline declaration")
        let some b := after.find? n | throw (IO.userError "missing candidate declaration")
        unless sameUnchanged a b do throw (IO.userError s!"unrelated declaration changed: {n}")
  let independent := fun es : Array Expr => es.all fun e =>
    e.getUsedConstants.all fun n => !members.contains n
  let scratch ← match helper with
    | none => pure before
    | some name => do
      let some (.defnInfo h) := after.find? name | throw (IO.userError "missing helper definition")
      unless h.safety == .safe && h.levelParams.isEmpty && independent #[h.type,h.value] &&
          importedRefs before after host none #[h.type,h.value] do
        throw (IO.userError "unsupported helper dependencies or type")
      let .ok scratch := before.addDeclCore 2000000 4096 (.defnDecl h) none
        | throw (IO.userError "kernel rejected re-elaborated helper")
      pure scratch
  for n in members do
    let some mod := owner before n | throw (IO.userError "missing original owner")
    let some (.defnInfo a) := before.find? n | throw (IO.userError "missing original definition")
    let some (.defnInfo b) := after.find? n | throw (IO.userError "missing replacement definition")
    unless a.safety == .safe && b.safety == .safe && a.levelParams.isEmpty && b.levelParams.isEmpty &&
        a.type == b.type && a.all == b.all &&
        (a.hints == b.hints || (a.hints.isRegular && b.hints.isRegular)) &&
        (helper.all fun h => b.value.getUsedConstants.contains h) && independent #[b.type,b.value] &&
        importedRefs before after mod helper #[b.type,b.value] do
      throw (IO.userError s!"unsupported replacement or changed signature: {n}")
    let .ok t := Kernel.check scratch {} b.value | throw (IO.userError s!"kernel rejected replacement: {n}")
    unless Kernel.isDefEqGuarded scratch {} t a.type && Kernel.isDefEqGuarded scratch {} a.value b.value do
      throw (IO.userError s!"re-elaborated replacement not definitionally equal: {n}")
    let oldAxioms ← axiomNames before n
    let newAxioms ← axiomNames after n
    unless newAxioms.all oldAxioms.contains do throw (IO.userError s!"replacement adds axioms: {n}")

unsafe def checkBundle (base candidate : System.FilePath) (host helper : Name)
    (members : Array Name) (retained : Array Name) : IO Unit :=
  checkReplacement base candidate host (some helper) (members.map Name.toString) retained

/-- In-place definitional rewrite: no helper insertion or new declaration. -/
unsafe def checkRewrite (base candidate : System.FilePath) (mod : Name)
    (target : String) : IO Json := do
  checkReplacement base candidate mod none #[target] #[mod]
  return Json.mkObj [("status", toJson "kernel-checked"), ("module", toJson mod.toString),
    ("target", toJson target), ("acceptanceEvidence", toJson false)]

/-- Single-file helpers are the one-module case of the same checker. -/
unsafe def checkHelper (base candidate : System.FilePath) (mod helper : Name)
    (members : Array Name) : IO Json := do
  checkBundle base candidate mod helper members #[mod]
  return Json.mkObj [("status", toJson "kernel-checked"), ("module", toJson mod.toString),
    ("helper", toJson helper.toString), ("members", toJson (members.map Name.toString)),
    ("acceptanceEvidence", toJson false)]

end LeanVerification.Structural

open Lean
unsafe def main (args : List String) : IO UInt32 := do
  if let ["--rewrite", base, candidate, mod, target] := args then
    IO.println (← LeanVerification.Structural.checkRewrite base candidate mod.toName target).compress
    return 0
  if let "--bundle" :: base :: candidate :: host :: helper :: tail := args then
    let retained := (tail.takeWhile (· != "--")).toArray.map String.toName
    let members := ((tail.dropWhile (· != "--")).drop 1).toArray.map String.toName
    LeanVerification.Structural.checkBundle base candidate host.toName helper.toName members retained
    IO.println (Json.mkObj [("status", toJson "kernel-checked"), ("host", toJson host),
      ("helper", toJson helper), ("members", toJson (members.map Name.toString)),
      ("retainedModules", toJson (retained.map Name.toString)), ("acceptanceEvidence", toJson false)]).compress
    return 0
  let base :: candidate :: mod :: helper :: members := args
    | throw (IO.userError "provide baseline root, candidate root, module, helper and members")
  IO.println (← LeanVerification.Structural.checkHelper base candidate mod.toName helper.toName
    (members.toArray.map String.toName)).compress
  return 0
