import GIR.Complexity.Composition.PolyTAssignmentCompiler
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedAssignmentClauses
import GIR.Complexity.Composition.NumberedHintVector

/-! Numbered counterparts of the existing compiler certificates. -/
namespace GIR.Complexity.PolyTAssignmentFactors
open Groundwork GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTContractionRun PolyTContractionTable PolyTIncidenceProduction PolyTOccupiedCopies
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def fullBits_numbered : NumberedPolyTWitness fullBits := by
  unfold fullBits
  exact NumberedPolyTWitness.map (f := fun (p : FullBitsInput) j => assigned (p.2,j))
    (NumberedPolyTWitness.comp assigned_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.snd NumberedPolyTWitness.id'.snd))
    (NumberedPolyTWitness.range (NumberedPolyTWitness.unary_of_length NumberedPolyTWitness.id'.fst))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def vectorFor_numbered : NumberedPolyTWitness vectorFor := by
  unfold vectorFor
  let hs : NumberedPolyTWitness (fun p : VectorQuery => p.2.2.map fun s => (s.2.2.2,s.1.2)) :=
    NumberedPolyTWitness.map (f:=fun (_ : VectorQuery) (s : SlotData) => (s.2.2.2,s.1.2)) (by numbered_fun) NumberedPolyTWitness.id'.snd.snd
  exact NumberedPolyTWitness.comp PolyTHintVector.vector_numbered
    (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.fst (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.snd.snd.snd.fst
      (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd.fst (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.snd.snd.snd.snd.snd hs))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def blockHeadCheck_numbered : NumberedPolyTWitness blockHeadCheck := by
  let C := BlockHeadInput
  let a : NumberedPolyTWitness (fun p : C => p.1.1.2.2.2.1) := NumberedPolyTWitness.id'.fst.fst.snd.snd.snd.fst
  let color : NumberedPolyTWitness (fun p : C => p.1.1.2.2.2.2.1) := NumberedPolyTWitness.id'.fst.fst.snd.snd.snd.snd.fst
  let l := NumberedPolyTWitness.getD (NumberedPolyTWitness.id'.snd.snd.snd.fst.fst : NumberedPolyTWitness (fun p : C => p.2.2.2.1.1)) a (NumberedPolyTWitness.const 0)
  let r := NumberedPolyTWitness.getD (NumberedPolyTWitness.id'.snd.snd.snd.fst.snd : NumberedPolyTWitness (fun p : C => p.2.2.2.1.2)) a (NumberedPolyTWitness.const 0)
  let eta := NumberedPolyTWitness.getD (NumberedPolyTWitness.id'.fst.fst.snd.fst : NumberedPolyTWitness (fun p : C => p.1.1.2.1)) NumberedPolyTWitness.id'.fst.snd.snd (NumberedPolyTWitness.const [])
  let gamma := NumberedPolyTWitness.getD (NumberedPolyTWitness.id'.fst.fst.snd.snd.fst : NumberedPolyTWitness (fun p : C => p.1.1.2.2.1)) NumberedPolyTWitness.id'.fst.snd.snd (NumberedPolyTWitness.const [])
  have v (b : Bool) : NumberedPolyTWitness (fun p : C => vectorFor (p.1.1,b,p.1.2.1)) :=
    NumberedPolyTWitness.comp vectorFor_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.fst (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const b) NumberedPolyTWitness.id'.fst.snd.fst))
  let h := NumberedPolyTWitness.comp addData_numbered (NumberedPolyTWitness.prodMk gamma (v true))
  exact NumberedPolyTWitness.and' (NumberedPolyTWitness.or' (NumberedPolyTWitness.not' (NumberedPolyTWitness.beq' color l)) (NumberedPolyTWitness.beq' (v false) gamma))
    (NumberedPolyTWitness.or' (NumberedPolyTWitness.not' (NumberedPolyTWitness.beq' color r)) (NumberedPolyTWitness.beq' h eta))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def blockCheck_numbered : NumberedPolyTWitness blockCheck := by
  unfold blockCheck
  exact NumberedPolyTWitness.optionElim (f:=fun (p : BlockInput) s => blockHeadCheck (p,s))
    (NumberedPolyTWitness.head? NumberedPolyTWitness.id'.snd.fst) (NumberedPolyTWitness.const true) blockHeadCheck_numbered

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def checks_numbered : NumberedPolyTWitness checks := by
  unfold checks
  exact NumberedPolyTWitness.all (f:=fun (p : ChecksInput) b => blockCheck (p.1,b))
    (NumberedPolyTWitness.comp blockCheck_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.fst NumberedPolyTWitness.id'.snd))
    (NumberedPolyTWitness.comp zipIdx_numbered NumberedPolyTWitness.id'.snd)

end GIR.Complexity.PolyTAssignmentFactors
