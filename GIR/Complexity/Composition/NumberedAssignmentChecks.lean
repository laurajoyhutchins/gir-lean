import GIR.Complexity.Composition.PolyTAssignmentCompiler
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Composition.NumberedAssignmentClauses
import GIR.Complexity.Composition.NumberedHintVector

/-! Numbered counterparts of the existing compiler certificates. -/
namespace GIR.Complexity.PolyTAssignmentFactors
open Groundwork GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTContractionRun PolyTContractionTable PolyTIncidenceProduction PolyTOccupiedCopies
open PolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def fullBits_numbered : PolyTWitness fullBits := by
  unfold fullBits
  exact PolyTWitness.map (f := fun (p : FullBitsInput) j => assigned (p.2,j))
    (PolyTWitness.comp assigned_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.snd PolyTWitness.id'.snd))
    (PolyTWitness.range (PolyTWitness.unary_of_length PolyTWitness.id'.fst))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def vectorFor_numbered : PolyTWitness vectorFor := by
  unfold vectorFor
  let hs : PolyTWitness (fun p : VectorQuery => p.2.2.map fun s => (s.2.2.2,s.1.2)) :=
    PolyTWitness.map (f:=fun (_ : VectorQuery) (s : SlotData) => (s.2.2.2,s.1.2)) (by numbered_fun) PolyTWitness.id'.snd.snd
  exact PolyTWitness.comp PolyTHintVector.vector_numbered
    (PolyTWitness.prodMk PolyTWitness.id'.fst.fst (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.snd.snd.fst
      (PolyTWitness.prodMk PolyTWitness.id'.snd.fst (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.snd.snd.snd.snd hs))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def blockHeadCheck_numbered : PolyTWitness blockHeadCheck := by
  let C := BlockHeadInput
  let a : PolyTWitness (fun p : C => p.1.1.2.2.2.1) := PolyTWitness.id'.fst.fst.snd.snd.snd.fst
  let color : PolyTWitness (fun p : C => p.1.1.2.2.2.2.1) := PolyTWitness.id'.fst.fst.snd.snd.snd.snd.fst
  let l := PolyTWitness.getD (PolyTWitness.id'.snd.snd.snd.fst.fst : PolyTWitness (fun p : C => p.2.2.2.1.1)) a (PolyTWitness.const 0)
  let r := PolyTWitness.getD (PolyTWitness.id'.snd.snd.snd.fst.snd : PolyTWitness (fun p : C => p.2.2.2.1.2)) a (PolyTWitness.const 0)
  let eta := PolyTWitness.getD (PolyTWitness.id'.fst.fst.snd.fst : PolyTWitness (fun p : C => p.1.1.2.1)) PolyTWitness.id'.fst.snd.snd (PolyTWitness.const [])
  let gamma := PolyTWitness.getD (PolyTWitness.id'.fst.fst.snd.snd.fst : PolyTWitness (fun p : C => p.1.1.2.2.1)) PolyTWitness.id'.fst.snd.snd (PolyTWitness.const [])
  have v (b : Bool) : PolyTWitness (fun p : C => vectorFor (p.1.1,b,p.1.2.1)) :=
    PolyTWitness.comp vectorFor_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.fst (PolyTWitness.prodMk (PolyTWitness.const b) PolyTWitness.id'.fst.snd.fst))
  let h := PolyTWitness.comp addData_numbered (PolyTWitness.prodMk gamma (v true))
  exact PolyTWitness.and' (PolyTWitness.or' (PolyTWitness.not' (PolyTWitness.beq' color l)) (PolyTWitness.beq' (v false) gamma))
    (PolyTWitness.or' (PolyTWitness.not' (PolyTWitness.beq' color r)) (PolyTWitness.beq' h eta))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def blockCheck_numbered : PolyTWitness blockCheck := by
  unfold blockCheck
  exact PolyTWitness.optionElim (f:=fun (p : BlockInput) s => blockHeadCheck (p,s))
    (PolyTWitness.head? PolyTWitness.id'.snd.fst) (PolyTWitness.const true) blockHeadCheck_numbered

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def checks_numbered : PolyTWitness checks := by
  unfold checks
  exact PolyTWitness.all (f:=fun (p : ChecksInput) b => blockCheck (p.1,b))
    (PolyTWitness.comp blockCheck_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.fst PolyTWitness.id'.snd))
    (PolyTWitness.comp zipIdx_numbered PolyTWitness.id'.snd)

end GIR.Complexity.PolyTAssignmentFactors
