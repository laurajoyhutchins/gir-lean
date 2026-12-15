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
    | .defnInfo a, .defnInfo b => a.value == b.value && a.safety == b.safety && a.hints == b.hints
    | .thmInfo a, .thmInfo b => a.value == b.value
    | _, _ => false

private def axiomNames (env : Environment) (n : Name) : IO (Array Name) := do
  let (xs, _) ← (Lean.collectAxioms n : CoreM (Array Name)).toIO
    {fileName := "HelperRoundTrip", fileMap := default} {env}
  return xs

/-- The caller compiles the two versions into separate roots with the same
import search path and options. Reject local helper dependencies, changed
unrelated declarations, additional axioms, and non-definitional replacements. -/
unsafe def checkHelper (base candidate : System.FilePath) (mod helper : Name)
    (members : Array Name) : IO Json := do
  if members.size < 2 || members.size > 8 || (members.toList.eraseDups.length != members.size) ||
      members.contains helper then throw (IO.userError "invalid helper member list")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let paths ← searchPathRef.get
  searchPathRef.set (base :: paths)
  let before ← importModules #[{module := mod}] {} (loadExts := true)
  searchPathRef.set (candidate :: paths)
  enableInitializersExecution
  let after ← importModules #[{module := mod}] {} (loadExts := true)
  unless before.header.moduleNames == after.header.moduleNames do
    throw (IO.userError "candidate changed import closure")
  for dep in before.header.moduleNames do
    if dep != mod then
      searchPathRef.set (base :: paths)
      let a ← realPathNormalized (← findOLean dep)
      searchPathRef.set (candidate :: paths)
      let b ← realPathNormalized (← findOLean dep)
      unless a == b do throw (IO.userError s!"candidate redirected import: {dep}")
  searchPathRef.set paths
  let originalNames := localNames before mod
  let editedNames := localNames after mod
  unless members.all originalNames.contains && !before.contains helper &&
      editedNames == (originalNames.push helper).qsort Name.lt do
    throw (IO.userError "candidate changed the module declaration inventory")
  for n in originalNames do
    unless members.contains n do
      let some a := before.find? n | throw (IO.userError "missing baseline declaration")
      let some b := after.find? n | throw (IO.userError "missing candidate declaration")
      unless sameUnchanged a b do throw (IO.userError s!"unrelated declaration changed: {n}")
  let some (.defnInfo h) := after.find? helper | throw (IO.userError "missing helper definition")
  unless h.safety == .safe && h.levelParams.isEmpty && importedRefs before after mod none #[h.type,h.value] do
    throw (IO.userError "unsupported helper dependencies or type")
  let .ok scratch := before.addDeclCore 2000000 4096 (.defnDecl h) none
    | throw (IO.userError "kernel rejected re-elaborated helper")
  for n in members do
    let some (.defnInfo a) := before.find? n | throw (IO.userError "missing original definition")
    let some (.defnInfo b) := after.find? n | throw (IO.userError "missing replacement definition")
    unless a.safety == .safe && b.safety == .safe && a.levelParams.isEmpty && b.levelParams.isEmpty &&
        a.type == b.type && b.value.getUsedConstants.contains helper && importedRefs before after mod (some helper) #[b.type,b.value] do
      throw (IO.userError s!"unsupported replacement or changed signature: {n}")
    let .ok t := Kernel.check scratch {} b.value | throw (IO.userError s!"kernel rejected replacement: {n}")
    unless Kernel.isDefEqGuarded scratch {} t a.type && Kernel.isDefEqGuarded scratch {} a.value b.value do
      throw (IO.userError s!"re-elaborated replacement not definitionally equal: {n}")
    let oldAxioms ← axiomNames before n
    let newAxioms ← axiomNames after n
    unless newAxioms.all oldAxioms.contains do throw (IO.userError s!"replacement adds axioms: {n}")
  return Json.mkObj [("status", toJson "kernel-checked"), ("module", toJson mod.toString),
    ("helper", toJson helper.toString), ("members", toJson (members.map Name.toString)),
    ("acceptanceEvidence", toJson false)]

end LeanVerification.Structural

unsafe def main (args : List String) : IO UInt32 := do
  let base :: candidate :: mod :: helper :: members := args
    | throw (IO.userError "provide baseline root, candidate root, module, helper and members")
  IO.println (← LeanVerification.Structural.checkHelper base candidate mod.toName helper.toName
    (members.toArray.map String.toName)).compress
  return 0
