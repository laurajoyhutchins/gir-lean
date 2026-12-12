import Lean
import GIR.Complexity.Composition.PolyTFinalTheorem

/-! Read-only declaration-reference inventory. This is not a kernel
qualification, a proof of semantic equivalence, or a deletion oracle. -/
open Lean Elab Command

private def auditRoots : Array Name := #[
  `GIR.Complexity.PolyTPreparationRun.preparation_runs,
  `GIR.Complexity.PolyTContractionRun.contraction_returns_owned_sum,
  `GIR.Complexity.PolyTLeafRun.leaf_returns_modelCount,
  `GIR.Complexity.PolyTUniformHost.exists_tm_outputsInTime_uniform,
  `GIR.Complexity.PolyTAssignmentFactors.assignmentStep_poly,
  `GIR.Complexity.PolyTAssignmentFactors.preparedCounterCompiler,
  `GIR.Complexity.PolyTDenseTraversal.body_runs_exact,
  `GIR.Complexity.PolyTLeafRun.leaf_exact_subexponential_of_dense_bound,
  `GIR.Complexity.PolyTContractionRun.contraction_polynomial_in_dimensions,
  `GIR.Complexity.PolyTDenseTraversal.preparedCounter_polynomial_in_traversalDimensions,
  `GIR.Complexity.PolyTDenseTraversal.preparedCounter_polynomial_in_dimensions,
  `GIR.Complexity.PolyTLeafRun.geographicLeafCompiler,
  `GIR.Complexity.PolyTLeafRun.reduced_validGraph,
  `GIR.Complexity.PolyTDenseTraversal.structuralExponent_sublinear,
  `GIR.Complexity.PolyTDenseTraversal.scheduled_radices_prod,
  `GIR.Complexity.PolyTDenseTraversal.scheduled_physical_dimensions,
  `GIR.Complexity.PolyTDenseTraversal.scheduled_dimensions_subexponential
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
