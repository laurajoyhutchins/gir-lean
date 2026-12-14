import Lean
import GIR.Complexity.Composition.ConventionalETH
import GIR.Complexity.Composition.ConventionalTuringMachine

/-! Deliberately strict diagnostic: report all named roots before failing.
No theorem is weakened or replaced by an admission. -/
open Lean Elab Command

run_cmd do
  let roots : Array Name := #[
    `GIR.Complexity.PolyTFinalTheorem.theMachine,
    `GIR.Complexity.PolyTFinalTheorem.theMachine_accepts,
    `GIR.Complexity.PolyTFinalTheorem.theMachine_split_time_envelope,
    `GIR.Complexity.PolyTFinalTheorem.exists_subexponential_countSAT,
    `GIR.Complexity.PolyTFinalTheorem.wordCounter_compiles_with_polynomial_overhead,
    `GIR.Complexity.ConstructiveHost.concreteWordCounterNumbered,
    `Groundwork.TM.ContractMachine.numbering,
    `Groundwork.TM.ContractMachine.numbered,
    `Groundwork.TM.ContractMachine.numberedConstructive,
    `GIR.Complexity.PolyTFrozenLowering.exists_compiled_program_with_polynomial_overhead]
  let mut failures : Array Name := #[]
  for root in roots do
    let axs ← Lean.collectAxioms root
    logInfo m!"Choice audit: {root}: {axs}"
    if axs.contains `Classical.choice then
      failures := failures.push root
  unless failures.isEmpty do
    throwError m!"Classical.choice is reachable from {failures.size} roots: {failures}"
