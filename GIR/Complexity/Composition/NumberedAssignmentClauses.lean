import GIR.Complexity.Composition.PolyTAssignmentCompiler
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedAssignmentFactors

/-! Numbered counterparts of the existing compiler certificates. -/
namespace GIR.Complexity.PolyTAssignmentFactors
open Groundwork GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTContractionRun PolyTContractionTable PolyTIncidenceProduction PolyTOccupiedCopies
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def factorData_numbered : NumberedPolyTWitness factorData := by
  let a : NumberedPolyTWitness (fun p : FactorInput => p.1.1) := NumberedPolyTWitness.id'.fst.fst
  let positive : NumberedPolyTWitness (fun p : FactorInput => p.2.1.2.2.2.1) := NumberedPolyTWitness.id'.snd.fst.snd.snd.snd.fst
  have h₁ : NumberedPolyTWitness (fun p : FactorInput => scalarData (p.1.1,bif p.2.1.2.2.2.1 then -1 else 1)) :=
    NumberedPolyTWitness.comp scalarData_numbered (NumberedPolyTWitness.prodMk a (NumberedPolyTWitness.cond' positive (NumberedPolyTWitness.const (-1:Int)) (NumberedPolyTWitness.const 1)))
  have h₂ : NumberedPolyTWitness (fun p : FactorInput => linearData (p.1,false,p.2.1)) :=
    NumberedPolyTWitness.comp linearData_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const false) NumberedPolyTWitness.id'.snd.fst))
  have h₃ : NumberedPolyTWitness (fun p : FactorInput => scalarData (p.1.1,1)) :=
    NumberedPolyTWitness.comp scalarData_numbered (NumberedPolyTWitness.prodMk a (NumberedPolyTWitness.const 1))
  have h₄ := NumberedPolyTWitness.comp addData_numbered (NumberedPolyTWitness.prodMk h₃ (NumberedPolyTWitness.comp negData_numbered h₂))
  exact NumberedPolyTWitness.cond' NumberedPolyTWitness.id'.snd.snd h₁ (NumberedPolyTWitness.cond' positive h₄ h₂)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def clauseIncidences_numbered : NumberedPolyTWitness clauseIncidences := by
  unfold clauseIncidences
  exact NumberedPolyTWitness.filter (f := fun (p : ClauseInput) (e : IncidenceData × Bool) => e.1.1.1 == p.2.2)
    (NumberedPolyTWitness.beq' NumberedPolyTWitness.id'.snd.fst.fst.fst NumberedPolyTWitness.id'.fst.snd.snd) NumberedPolyTWitness.id'.snd.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def clauseData_numbered : NumberedPolyTWitness clauseData := by
  have h₁ : NumberedPolyTWitness (fun p : ClauseInput => (clauseIncidences p).map fun e => factorData (p.1,e)) :=
    NumberedPolyTWitness.map (f := fun (p : ClauseInput) e => factorData (p.1,e))
      (NumberedPolyTWitness.comp factorData_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.fst NumberedPolyTWitness.id'.snd)) clauseIncidences_numbered
  have h₂ := NumberedPolyTWitness.comp negData_numbered (NumberedPolyTWitness.comp productData_numbered (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.id'.fst.fst : NumberedPolyTWitness (fun p : ClauseInput => p.1.1)) h₁))
  have h₃ := NumberedPolyTWitness.comp scalarData_numbered (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.id'.fst.fst : NumberedPolyTWitness (fun p : ClauseInput => p.1.1)) (NumberedPolyTWitness.const 1))
  have h₄ := NumberedPolyTWitness.comp addData_numbered (NumberedPolyTWitness.prodMk h₃ h₂)
  exact NumberedPolyTWitness.cond' (NumberedPolyTWitness.any (f:=fun (_ : ClauseInput) e => e.2) NumberedPolyTWitness.id'.snd.snd clauseIncidences_numbered) h₂ h₄

end GIR.Complexity.PolyTAssignmentFactors
