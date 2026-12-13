import Lean

/-! Appended after the imports of the exact replayed module list by check.sh.
    Inspect kernel-environment declarations, not just explicit print commands. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Compute module ownership once; `moduleNames` maps the entire import array.
  let moduleNames := env.header.moduleNames
  let names := env.constants.fold (fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let moduleName := moduleNames[idx.toNat]!
      if (#[`GIR, `GIRTests, `OAI, `ToTuring, `StepMachines, `Groundwork, `AnthropicProbe,
            `GIRHostSize, `GIRHostTerminal, `GIRHostResult, `GIRSignedFold,
            `StepMachineStatements, `NetworkStatements, `ThreeSatStatement,
            `FrozenContract, `ContractInput, `FinalAcceptance, `RawCounter,
            `ContractGIRBridge, `CounterTests] : Array Name).any
            (fun pfx => pfx.isPrefixOf moduleName) then acc.push name else acc
    | none => acc) (#[] : Array Name)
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
