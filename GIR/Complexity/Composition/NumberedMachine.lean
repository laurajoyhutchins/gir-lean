import GIR.Complexity.Composition.NumberedAssignmentCompiler

/-! Closed data-valued compiler for the existing GIR word counter.
No executable transition is obtained from a choice of a propositional witness. -/
namespace GIR.Complexity.ConstructiveHost
open Groundwork GIR.Contract.V1

def concreteContractionNumbered : NumberedStepped PolyTContractionRun.machine :=
  PolyTContractionRun.contraction_numbered PolyTAssignmentFactors.assignmentStep_numbered

def concreteDenseNumbered : NumberedStepped PolyTLeafRun.preparedCounter :=
  PolyTDenseTraversal.body_numbered PolyTContractionRun.machine concreteContractionNumbered

def concreteLeafNumbered : NumberedStepped PolyTLeafRun.geographicLeaf :=
  PolyTLeafRun.concreteLeaf_numbered concreteDenseNumbered

def concreteWordCounterNumbered : NumberedStepped PolyTContractCounter.wordCounter :=
  assembleWordCounter (PolyTDFS.concreteCounter_numbered concreteLeafNumbered)

/-- The complete numbered program, with no remaining compiler argument. -/
def executableMachine : Program :=
  assembleFromContraction concreteContractionNumbered

theorem executableMachine_accepts : Accepts executableMachine :=
  assembleFromContraction_accepts concreteContractionNumbered

#print axioms concreteWordCounterNumbered
#print axioms executableMachine_accepts
end GIR.Complexity.ConstructiveHost
