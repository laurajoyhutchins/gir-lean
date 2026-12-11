import Lean
import GIR.Complexity.Composition.UniformCount
import GIR.Complexity.Mathematical.UniformResourceEnvelope
import GIR.Complexity.Representation.PolyTScheduledConsumer
import GIR.Complexity.Geography.PolyTPreparationRun
import GIR.Complexity.Composition.PolyTContractionRun
import GIR.Complexity.Composition.PolyTAssignmentCompiler
import GIR.Complexity.Composition.PolyTLeafRun
import GIR.Complexity.Composition.PolyTUniformHost

/-! Read-only declaration-reference inventory. This is not a kernel
qualification, a proof of semantic equivalence, or a deletion oracle. -/
open Lean Elab Command

private def auditRoots : Array Name := #[
  `GIR.SAT.Sparsification.uniformCount_exact,
  `GIR.Complexity.Mathematical.UniformResourceEnvelope.uniform_polynomial_charged_count,
  `GIR.Complexity.PolyTScheduledConsumer.scheduled_consumer_execution,
  `GIR.Complexity.PolyTPreparationRun.runs,
  `GIR.Complexity.PolyTContractionRun.runs_exact,
  `GIR.Complexity.PolyTLeafRun.runs_exact,
  `GIR.Complexity.PolyTUniformHost.uniform_host_result,
  `GIR.Complexity.PolyTAssignmentFactors.assignmentStep_poly,
  `GIR.Complexity.PolyTAssignmentFactors.preparedCounterCompiler
]

private def owner (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

private def internal (env : Environment) (n : Name) : Bool :=
  match owner env n with
  | some m => (`GIR).isPrefixOf m
  | none => false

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
run_cmd do
  let env ← getEnv
  for root in auditRoots do
    unless internal env root do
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
            if internal env d then
              IO.println s!"edge\t{root}\t{n}\t{d}"
              unless seen.contains d do
                pending := pending.push d
            else
              boundary := boundary.insert d
              IO.println s!"external\t{root}\t{n}\t{d}"
    let axs ← Lean.collectAxioms root
    IO.println s!"summary\t{root}\t{seen.size}\t{boundary.size}\t{axs}"
