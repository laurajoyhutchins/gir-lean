import Lean

/-! Shared read-only inspection of the elaborated environment.
The Python driver appends a command with explicit module ownership.
Axiom qualification uses Lean's native collector. -/
open Lean Elab Command

namespace GIRInspect

private def owner (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

private def internal (modules : Array Name) (env : Environment) (n : Name) : Bool :=
  match owner env n with
  | some m => modules.contains m
  | none => false

private def catalog (modules : Array Name) (env : Environment) : Array Name :=
  env.constants.fold (fun acc n _ =>
    if internal modules env n then acc.push n else acc) (#[] : Array Name)

private def refs (c : ConstantInfo) : Array Name := Id.run do
  let mut ds := c.type.getUsedConstants
  if let some v := c.value? true then
    ds := ds ++ v.getUsedConstants
  match c with
  | .inductInfo v => ds := ds ++ v.ctors.toArray
  | .recInfo v =>
    for rule in v.rules do
      ds := ds.push rule.ctor
      ds := ds ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return ds

set_option maxHeartbeats 0 in
def auditAxioms (modules : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := catalog modules env
  if names.isEmpty then
    throwError "No GIR declarations found for axiom qualification"
  for name in names.qsort Name.lt do
    let axs ← Lean.collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError m!"Unauthorized axioms in {name}: {unexpected}"
    let axNames := String.intercalate ", " (axs.toList.map toString)
    IO.println s!"Axiom audit: {name} depends on axioms: [{axNames}]"
  logInfo m!"Qualified {names.size} repository declarations against the foundational axiom allowlist"

set_option maxHeartbeats 0 in
def auditClosure (auditRoots modules : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  for root in auditRoots do
    unless internal modules env root do
      throwError m!"Missing repository audit root: {root}"
    let mut pending := #[root]
    let mut seen : Std.HashSet Name := {}
    let mut boundary : Std.HashSet Name := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      unless seen.contains n do
        seen := seen.insert n
        let some c := env.find? n
          | throwError m!"Missing declaration: {n}"
        let some m := owner env n
          | throwError m!"Missing module owner: {n}"
        IO.println s!"node\t{root}\t{m}\t{n}"
        let mut emitted : Std.HashSet Name := {}
        for d in (refs c).qsort Name.lt do
          unless emitted.contains d do
            emitted := emitted.insert d
            if internal modules env d then
              IO.println s!"edge\t{root}\t{n}\t{d}"
              unless seen.contains d do
                pending := pending.push d
            else
              boundary := boundary.insert d
              IO.println s!"external\t{root}\t{n}\t{d}"
    let axs ← Lean.collectAxioms root
    IO.println s!"summary\t{root}\t{seen.size}\t{boundary.size}\t{axs}"

private def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

set_option maxHeartbeats 0 in
def auditStatements (modules : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let names := catalog modules env
  if names.isEmpty then
    throwError "No first-party declarations found"
  for n in names.qsort Name.lt do
    let some c := env.find? n | throwError m!"Missing declaration: {n}"
    let some m := owner env n | throwError m!"Missing owner: {n}"
    let typ ← liftTermElabM do Meta.ppExpr c.type
    let row := Json.mkObj [
      ("module", toJson m.toString),
      ("name", toJson n.toString),
      ("kind", toJson (declarationKind c)),
      ("privateName", toJson (n.toString.startsWith "_private.")),
      ("type", toJson typ.pretty)]
    IO.println row.compress

end GIRInspect
