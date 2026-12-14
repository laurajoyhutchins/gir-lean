import GIR.Complexity.Composition.NumberedAssignmentCompiler
import GIR.Complexity.Composition.PolyTConcreteLeafResources

/-! Closed data-valued compiler for the existing GIR word counter.
No executable transition is obtained from a choice of a propositional witness. -/
namespace GIR.Complexity.ConstructiveHost
open Groundwork GIR.Contract.V1

def concreteContractionNumbered : NumberedStepped PolyTContractionRun.machine :=
  PolyTContractionRun.contraction_numbered PolyTAssignmentFactors.assignmentStep_numbered

def concreteDenseNumbered : NumberedStepped PolyTLeafRun.preparedCounter :=
  PolyTDenseTraversal.body_numbered PolyTContractionRun.machine concreteContractionNumbered

/-- The actual assignment compiler supplies the local mass allowance.
The witness is computational data, not a choice of a PolyT proof. -/
def concretePreparedStorageBound : Nat → Nat :=
  PolyTDenseTraversal.preparedStorageBound
    (PolyTContractionRun.incrementAllowance PolyTAssignmentFactors.assignmentStep_numbered.witness)

def concretePreparedStorageWitness : PBWitness concretePreparedStorageBound :=
  PolyTDenseTraversal.preparedStorageWitness _
    (PolyTContractionRun.incrementAllowanceWitness PolyTAssignmentFactors.assignmentStep_numbered.witness)

open GIR.Counting GIR.RobustRetrieval in
theorem concretePreparedCounter_runs (p : GIR.Geography.Prepared) (c E : Nat)
    (hn : p.keys.Nodup) (hk : ∀ u ∈ p.keys, weight u ≤ p.d)
    (hd : PolyTDenseTraversal.PhysicalDimensions (PolyTPreparationRun.encodePrepared p,c) E) :
    (PolyTDenseTraversal.body PolyTContractionRun.machine).Runs (PolyTPreparationRun.encodePrepared p,c)
      (PolyTDenseTraversal.preparedTimeBound E) (concretePreparedStorageBound E)
      (countWithScheme (GIR.Geography.preparedView p) c).toNat :=
  PolyTDenseTraversal.preparedCounter_runs_with_increment _
    (PolyTContractionRun.incrementAllowance_sound PolyTAssignmentFactors.assignmentStep_numbered.witness)
    p c E hn hk hd

open PolyTLeafRun PolyTOccurrenceRun in
/-- The scheduled leaf now consumes the independent storage degree. -/
theorem concreteDenseCounter_subexponential (C : Nat) :
    ExactSubexponentialTimeSpaceOn preparedCounter (AdmittedTerminal C) expected
      reducedLeafModelCount originalVariableCount leafInputBase :=
  denseCounter_exact_subexponential_with_storage C
    concretePreparedStorageBound concretePreparedStorageWitness.scale
    concretePreparedStorageWitness.degree concretePreparedStorageWitness.le_separate
    (fun p c E hn hk hd => concretePreparedCounter_runs p c E hn hk hd)

open PolyTLeafRun PolyTOccurrenceRun in
theorem concreteGeographicLeaf_subexponential (C : Nat) :
    ExactSubexponentialTimeSpaceOn geographicLeaf (AdmittedTerminal C) id leafModelCount
      originalVariableCount leafInputBase :=
  leaf_exact_subexponential_of_dense_bound_split preparedCounter C
    (concreteDenseCounter_subexponential C)

def concreteLeafNumbered : NumberedStepped PolyTLeafRun.geographicLeaf :=
  PolyTLeafRun.concreteLeaf_numbered concreteDenseNumbered

def concreteWordCounterNumbered : NumberedStepped PolyTContractCounter.wordCounter :=
  assembleWordCounter (PolyTDFS.concreteCounter_numbered concreteLeafNumbered)

/-- The complete numbered program, with no remaining compiler argument. -/
def executableMachine : Program :=
  assembleFromContraction concreteContractionNumbered

theorem executableMachine_accepts : Accepts executableMachine :=
  assembleFromContraction_accepts concreteContractionNumbered

#print axioms concreteGeographicLeaf_subexponential
#print axioms concretePreparedCounter_runs
#print axioms concretePreparedStorageWitness
#print axioms concreteWordCounterNumbered
#print axioms executableMachine_accepts
end GIR.Complexity.ConstructiveHost
