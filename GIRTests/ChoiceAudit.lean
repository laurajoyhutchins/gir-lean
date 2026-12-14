import Lean
import GIR.Complexity.Composition.ConventionalETH
import GIR.Complexity.Composition.ConventionalTuringMachine
import GIR.Complexity.Composition.ExecutionFinalInjection
import GIR.Complexity.Composition.BinaryTapeInterface

/-! Deliberately strict diagnostic: report all named roots before failing.
No theorem is weakened or replaced by an admission. -/
open Lean Elab Command

/-- Follow actual elaborated constant references, including proof bodies.
Report every direct boundary into a classical helper in the named closure.
This is supplemental to Lean's authoritative transitive axiom collector. -/
private def dependencies (c : ConstantInfo) : Array Name := Id.run do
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

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let roots : Array Name := #[
    `Groundwork.TM.LabelCode,
    `Groundwork.TM.LabelCode.sum,
    `Groundwork.TM.ContractMachine.program,
    `Groundwork.TM.ContractMachine.program_halts,
    `Groundwork.TM.Frag,
    `Groundwork.TM.Frag.seq,
    `Groundwork.TM.DeferredFrag.force,
    `GIR.Complexity.PeakRuns.fragPushBudget,
    `GIR.Contract.V1.Program,
    `GIR.Contract.V1.Program.Cfg,
    `GIR.Contract.V1.Program.step,
    `GIR.Contract.V1.Program.initCfg,
    `GIR.Contract.V1.Program.haltCfg,
    `GIR.Contract.V1.HaltsWithin,
    `GIR.Complexity.FiniteResources.sum,
    `GIR.Complexity.FiniteResources.maximum,
    `GIR.Complexity.FiniteResources.sum_le,
    `GIR.Complexity.FiniteResources.le_maximum,
    `GIR.Complexity.CompiledStackSpace.stackCells,
    `GIR.Complexity.CompiledStackSpace.pushBudget,
    `GIR.Complexity.CompiledStackSpace.prefix_space_bound,
    `GIR.Contract.V1.Accepts,
    `GIR.Complexity.PolyTFinalTheorem.theMachine,
    `GIR.Complexity.PolyTFinalTheorem.theMachine_accepts,
    `GIR.Complexity.PolyTFinalTheorem.theMachine_split_time_envelope,
    `GIR.Complexity.PolyTFinalTheorem.theMachine_compilation_bound,
    `GIR.Complexity.PolyTFinalTheorem.theMachine_accepts_via_injection,
    `GIR.Complexity.PolyTFinalTheorem.exists_subexponential_countSAT,
    `GIR.Complexity.PolyTFinalTheorem.wordCounter_compiles_with_polynomial_overhead,
    `GIR.Complexity.ConstructiveHost.concreteWordCounterNumbered,
    `Groundwork.TM.ContractMachine.numberedConstructive,
    `GIR.Complexity.ConstructiveHost.exists_compiled_program_with_polynomial_overhead,
    `GIR.Complexity.ETHCorollary.not_ETH,
    `GIR.Complexity.ConventionalETH.eth_is_false,
    `GIR.Complexity.ContractGIRBridge.count_eq,
    `GIR.SAT.Sparsification.rawCount_eq_listModelCount,
    `GIR.SAT.Sparsification.leaf_literalMass_le,
    `GIR.Complexity.ConventionalTuringMachine.tapeControl,
    `GIR.Complexity.ConventionalTuringMachine.tapeStateDecidableEq,
    `GIR.Complexity.ConventionalTuringMachine.tapeSupport,
    `GIR.Complexity.ConventionalTuringMachine.tapeSupport_sound,
    `GIR.Complexity.TapeControl.states_support,
    `GIR.Complexity.TapeControl.stackLabels_targets,
    `GIR.Complexity.ConventionalTuringMachine.binaryTapeMachine,
    `GIR.Complexity.ConventionalTuringMachine.binaryTapeState_finite,
    `GIR.Complexity.ConventionalTuringMachine.exists_subexponential_decideSAT_singleTape]
  let mut failures : Array Name := #[]
  for root in roots do
    let axs ← Lean.collectAxioms root
    logInfo m!"Choice audit: {root}: {axs}"
    if axs.contains `Classical.choice then
      failures := failures.push root
  let mut pending := failures
  let mut seen : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      if let some c := env.find? n then
        for d in dependencies c do
          if d == `Classical.choice || (`Classical).isPrefixOf d then
            logInfo m!"Choice boundary: {n} → {d}"
          unless seen.contains d do
            pending := pending.push d
  unless failures.isEmpty do
    throwError m!"Classical.choice is reachable from {failures.size} roots: {failures}"
