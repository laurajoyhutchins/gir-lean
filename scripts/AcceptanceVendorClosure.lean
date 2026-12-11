import Lean
import GIR
import GIRTests
import AnthropicProbe

/-! Enumerate actual kernel declaration references, including theorem bodies,
opaque values, mutual inductive families, constructors and recursor rules.
Traverse external declarations too: a package boundary is not a proof that
an external dependency cannot lead back to a repository declaration.
This is an environment reachability audit, not a source deletion oracle. -/
open Lean Elab Command

private def auditRoots : Array (String × Name) := #[
  ("machine", `GIR.Complexity.PolyTFinalTheorem.theMachine),
  ("acceptance", `GIR.Complexity.PolyTFinalTheorem.theMachine_accepts),
  ("typed", `GIR.Complexity.PolyTContractCounter.wordCounter),
  ("typed_uniform", `GIR.Complexity.PolyTDFS.concreteCounter_raw_runs_uniform),
  ("reference_exact", `GIR.SAT.Sparsification.uniformCount_exact),
  ("reference_charge", `GIR.Complexity.Mathematical.UniformResourceEnvelope.uniform_polynomial_charged_count)
]

private def owner (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

private def internal (env : Environment) (n : Name) : Bool :=
  match owner env n with
  | some m =>
    (#[`GIR, `GIRTests, `OAI, `ToTuring, `StepMachines, `Groundwork,
       `GIRHostResult, `GIRHostSize, `GIRHostTerminal, `GIRSignedFold,
       `AnthropicProbe, `StepMachineStatements, `NetworkStatements,
       `ThreeSatStatement, `FrozenContract, `ContractInput,
       `FinalAcceptance, `RawCounter, `ContractGIRBridge,
       `CounterTests] : Array Name).any (fun p => p.isPrefixOf m)
  | none => false

private def kind (c : ConstantInfo) : String :=
  match c with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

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
set_option maxRecDepth 4096 in
run_cmd do
  let env ← getEnv
  let mut lines : Array String := #["schema\t2"]
  let catalog := env.constants.fold (fun acc name _ =>
    if internal env name then acc.push name else acc) (#[] : Array Name)
  let mut catalogSet : Std.HashSet Name := {}
  for n in catalog.qsort Name.lt do
    catalogSet := catalogSet.insert n
    let some c := env.find? n | throwError m!"Missing catalog declaration: {n}"
    let some m := owner env n | throwError m!"Missing catalog module: {n}"
    lines := lines.push s!"decl\t{m}\t{n}\t{kind c}"
  let mut adjacency : Std.HashMap Name (Array Name) := {}
  for (tag, root) in auditRoots do
    unless catalogSet.contains root do
      throwError m!"Missing repository audit root: {root}"
    lines := lines.push s!"root\t{tag}\t{root}"
    let mut pending := #[root]
    let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
    let mut localCount := 0
    while !pending.isEmpty do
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
    let axs ← Lean.collectAxioms root
    let axNames := String.intercalate "," (axs.toList.map toString)
    lines := lines.push s!"summary\t{tag}\t{localCount}\t{seen.size}\t{axNames}"
    IO.println s!"Acceptance closure {tag}: {localCount} repository declarations, {seen.size} total, axioms [{axNames}]"
  IO.FS.writeFile "acceptance-closure.tsv" (String.intercalate "\n" lines.toList ++ "\n")
