import GIR.Complexity.Composition.PolyTAssignmentCompiler
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Composition.NumberedAssignmentFactors

/-! Numbered counterparts of the existing compiler certificates. -/
namespace GIR.Complexity.PolyTAssignmentFactors
open Groundwork GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTContractionRun PolyTContractionTable PolyTIncidenceProduction PolyTOccupiedCopies
open PolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def factorData_numbered : PolyTWitness factorData := by
  let a : PolyTWitness (fun p : FactorInput => p.1.1) := PolyTWitness.id'.fst.fst
  let positive : PolyTWitness (fun p : FactorInput => p.2.1.2.2.2.1) := PolyTWitness.id'.snd.fst.snd.snd.snd.fst
  have h₁ : PolyTWitness (fun p : FactorInput => scalarData (p.1.1,bif p.2.1.2.2.2.1 then -1 else 1)) :=
    PolyTWitness.comp scalarData_numbered (PolyTWitness.prodMk a (PolyTWitness.cond' positive (PolyTWitness.const (-1:Int)) (PolyTWitness.const 1)))
  have h₂ : PolyTWitness (fun p : FactorInput => linearData (p.1,false,p.2.1)) :=
    PolyTWitness.comp linearData_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst (PolyTWitness.prodMk (PolyTWitness.const false) PolyTWitness.id'.snd.fst))
  have h₃ : PolyTWitness (fun p : FactorInput => scalarData (p.1.1,1)) :=
    PolyTWitness.comp scalarData_numbered (PolyTWitness.prodMk a (PolyTWitness.const 1))
  have h₄ := PolyTWitness.comp addData_numbered (PolyTWitness.prodMk h₃ (PolyTWitness.comp negData_numbered h₂))
  exact PolyTWitness.cond' PolyTWitness.id'.snd.snd h₁ (PolyTWitness.cond' positive h₄ h₂)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def clauseIncidences_numbered : PolyTWitness clauseIncidences := by
  unfold clauseIncidences
  exact PolyTWitness.filter (f := fun (p : ClauseInput) (e : IncidenceData × Bool) => e.1.1.1 == p.2.2)
    (PolyTWitness.beq' PolyTWitness.id'.snd.fst.fst.fst PolyTWitness.id'.fst.snd.snd) PolyTWitness.id'.snd.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def clauseData_numbered : PolyTWitness clauseData := by
  have h₁ : PolyTWitness (fun p : ClauseInput => (clauseIncidences p).map fun e => factorData (p.1,e)) :=
    PolyTWitness.map (f := fun (p : ClauseInput) e => factorData (p.1,e))
      (PolyTWitness.comp factorData_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.fst PolyTWitness.id'.snd)) clauseIncidences_numbered
  have h₂ := PolyTWitness.comp negData_numbered (PolyTWitness.comp productData_numbered (PolyTWitness.prodMk (PolyTWitness.id'.fst.fst : PolyTWitness (fun p : ClauseInput => p.1.1)) h₁))
  have h₃ := PolyTWitness.comp scalarData_numbered (PolyTWitness.prodMk (PolyTWitness.id'.fst.fst : PolyTWitness (fun p : ClauseInput => p.1.1)) (PolyTWitness.const 1))
  have h₄ := PolyTWitness.comp addData_numbered (PolyTWitness.prodMk h₃ h₂)
  exact PolyTWitness.cond' (PolyTWitness.any (f:=fun (_ : ClauseInput) e => e.2) PolyTWitness.id'.snd.snd clauseIncidences_numbered) h₂ h₄

end GIR.Complexity.PolyTAssignmentFactors
