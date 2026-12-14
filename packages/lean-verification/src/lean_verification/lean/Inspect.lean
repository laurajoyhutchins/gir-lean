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

private def catalog (modules : Array Name) (env : Environment) : Array Name := Id.run do
  let mut selected : Std.HashSet Name := {}
  for m in modules do
    selected := selected.insert m
  let moduleNames := env.header.moduleNames
  return env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some idx => if selected.contains moduleNames[idx.toNat]! then acc.push n else acc
    | none => acc) (#[] : Array Name)

private def refs (c : ConstantInfo) : Array Name := Id.run do
  let mut ds := c.type.getUsedConstants
  if let some v := c.value? true then
    ds := ds ++ v.getUsedConstants
  match c with
  | .inductInfo v => ds := ds ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => ds := ds.push v.induct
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
    throwError "No project declarations found for axiom qualification"
  let mut failures : Array String := #[]
  for name in names.qsort Name.lt do
    let axs ← Lean.collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      failures := failures.push s!"{name}: {unexpected}"
    let axNames := String.intercalate ", " (axs.toList.map toString)
    IO.println s!"Axiom audit: {name} depends on axioms: [{axNames}]"
  unless failures.isEmpty do
    throwError m!"Unauthorized axioms in {failures.size} declarations:\n{String.intercalate "\n" failures.toList}"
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
set_option maxRecDepth 4096 in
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

/-! Schema 3 traverses external declarations as well as local declarations.
    Memoized adjacency is shared across roots, not across environments. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def auditAcceptance (auditRoots : Array (String × Name)) (modules : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  -- Bypass run_cmd's captured stdout/stderr for large exports. The
  -- default streams remain available for interactive use and small tests.
  let report ← match ← IO.getEnv "GIR_INSPECT_REPORT" with
    | some path => some <$> IO.FS.Handle.mk path .write
    | none => pure none
  let progress ← match ← IO.getEnv "GIR_INSPECT_PROGRESS" with
    | some path => some <$> IO.FS.Handle.mk path .write
    | none => pure none
  let emit (line : String) : IO Unit := do
    match report with
    | some h => h.putStrLn line
    | none => IO.println line
  let notify (line : String) : IO Unit := do
    match progress with
    | some h => h.putStrLn line; h.flush
    | none => IO.eprintln line
  notify s!"Acceptance inspector: cataloging {modules.size} repository modules"
  let mut lines : Array String := #["schema\t3"]
  let catalog := catalog modules env
  notify s!"Acceptance inspector: catalog contains {catalog.size} declarations"
  let mut catalogSet : Std.HashSet Name := {}
  for n in catalog.qsort Name.lt do
    catalogSet := catalogSet.insert n
    let some c := env.find? n | throwError m!"Missing catalog declaration: {n}"
    let some m := owner env n | throwError m!"Missing catalog module: {n}"
    lines := lines.push s!"decl\t{m}\t{n}\t{declarationKind c}"
  let mut adjacency : Std.HashMap Name (Array Name) := {}
  emit (String.intercalate "\n" lines.toList)
  lines := #[]
  for (tag, root) in auditRoots do
    notify s!"Acceptance inspector: starting {tag} ({root})"
    unless catalogSet.contains root do
      throwError m!"Missing repository audit root: {root}"
    lines := lines.push s!"root\t{tag}\t{root}"
    let mut pending := #[root]
    let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
    let mut localCount := 0
    let mut visited := 0
    while !pending.isEmpty do
      visited := visited + 1
      if visited % 5000 == 0 then
        notify s!"Acceptance inspector: {tag}, processed={visited}, pending={pending.size}, local={localCount}"
      let n := pending.back!
      pending := pending.pop
      let localNode := catalogSet.contains n
      if localNode then
        localCount := localCount + 1
        lines := lines.push s!"node\t{tag}\t{n}"
      let mut ds := #[]
      if let some cached := adjacency.get? n then
        ds := cached
      else
        let some c := env.find? n | throwError m!"Missing referenced declaration: {n}"
        let mut emitted : Std.HashSet Name := {}
        for d in refs c do
          unless emitted.contains d do
            emitted := emitted.insert d
            ds := ds.push d
        ds := ds.qsort Name.lt
        adjacency := adjacency.insert n ds
      for d in ds do
        if localNode || catalogSet.contains d then
          lines := lines.push s!"edge\t{tag}\t{n}\t{d}"
        unless seen.contains d do
          seen := seen.insert d
          pending := pending.push d
      if lines.size >= 4096 then
        emit (String.intercalate "\n" lines.toList)
        lines := #[]
    let axs ← Lean.collectAxioms root
    let axNames := String.intercalate "," (axs.toList.map toString)
    lines := lines.push s!"summary\t{tag}\t{localCount}\t{seen.size}\t{axNames}"
    emit (String.intercalate "\n" lines.toList)
    lines := #[]
    notify s!"Acceptance inspector: completed {tag}, local={localCount}, total={seen.size}"
  if let some h := report then
    h.flush

end GIRInspect
