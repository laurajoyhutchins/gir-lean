import GIR.Complexity.Composition.PolyTAssignmentCompiler
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Composition.NumberedAssignmentChecks
import GIR.Complexity.Composition.NumberedAdviceUnpack

/-! Numbered counterparts of the existing compiler certificates. -/
namespace GIR.Complexity.PolyTAssignmentFactors
open Groundwork Groundwork.Stepped GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTContractionRun PolyTContractionTable PolyTIncidenceProduction PolyTOccupiedCopies
open PolyTPreparationRun PolyTDenseTraversal
open PolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def data_numbered : PolyTWitness data := by unfold data; exact PolyTWitness.id'.fst.fst.fst.fst.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def unpackData_numbered : PolyTWitness unpackData := by
  unfold unpackData
  let h : PolyTWitness (fun p : PreparedData × List Nat => p.2.map Int.ofNat) :=
    PolyTWitness.map (f := fun (_ : PreparedData × List Nat) (j : Nat) => Int.ofNat j) (PolyTWitness.natCast (PolyTWitness.id'.snd : PolyTWitness (fun p : (PreparedData × List Nat) × Nat => p.2))) PolyTWitness.id'.snd
  exact PolyTWitness.comp PolyTAdviceUnpack.unpack_from_keys_numbered
    (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.fst (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.snd.fst h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def etaData_numbered : PolyTWitness etaData :=
  PolyTWitness.comp (g := fun x : ContractInput => (data x,x.1.1.1.2)) unpackData_numbered (PolyTWitness.prodMk data_numbered PolyTWitness.id'.fst.fst.fst.snd)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def gammaData_numbered : PolyTWitness gammaData :=
  PolyTWitness.comp (g := fun x : ContractInput => (data x,x.1.2)) unpackData_numbered (PolyTWitness.prodMk data_numbered PolyTWitness.id'.fst.snd)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def algebraData_numbered : PolyTWitness algebraData := by
  unfold algebraData
  let hx : PolyTWitness (fun x : ClusterInput => x.1.1) := PolyTWitness.id'.fst.fst
  let hw := PolyTWitness.mul (PolyTWitness.const 2) (PolyTWitness.comp data_numbered hx).fst.snd.fst
  exact PolyTWitness.prodMk (PolyTWitness.comp cap_numbered hx) (PolyTWitness.prodMk (PolyTWitness.comp axis_numbered hx)
    (PolyTWitness.prodMk hw PolyTWitness.id'.fst.snd))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentPairs_numbered : PolyTWitness assignmentPairs :=
  PolyTWitness.zip (PolyTWitness.comp vars_numbered PolyTWitness.id'.fst) PolyTWitness.id'.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def linearContext_numbered : PolyTWitness linearContext := by
  let hx : PolyTWitness (fun x : LocalInput => x.1.1.1) := PolyTWitness.id'.fst.fst.fst
  exact PolyTWitness.prodMk (PolyTWitness.comp algebraData_numbered PolyTWitness.id'.fst)
    (PolyTWitness.prodMk (PolyTWitness.comp data_numbered hx).snd.fst (PolyTWitness.prodMk (PolyTWitness.comp etaData_numbered hx) assignmentPairs_numbered))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def selectedData_numbered : PolyTWitness selectedData :=
  PolyTWitness.zip data_numbered.snd.snd.snd.fst PolyTWitness.id'.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def predicateData_numbered : PolyTWitness predicateData := data_numbered.fst.snd.snd.snd.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def rowData_numbered : PolyTWitness rowData := by
  let hp : PolyTWitness (fun x : ClusterInput => predicateData x.1.1) := PolyTWitness.comp predicateData_numbered PolyTWitness.id'.fst.fst
  let ha : PolyTWitness (fun x : ClusterInput => axis x.1.1) := PolyTWitness.comp axis_numbered PolyTWitness.id'.fst.fst
  let hf : PolyTWitness (fun p : ClusterInput × Nat => ((predicateData p.1.1.1).getD p.2 []).getD (axis p.1.1.1) 0 == p.1.2) :=
    PolyTWitness.beq' (PolyTWitness.getD (PolyTWitness.getD (PolyTWitness.comp (g := fun p : ClusterInput × Nat => p.1) hp PolyTWitness.id'.fst) PolyTWitness.id'.snd (PolyTWitness.const []))
      (PolyTWitness.comp (g := fun p : ClusterInput × Nat => p.1) ha PolyTWitness.id'.fst) (PolyTWitness.const 0)) PolyTWitness.id'.fst.snd
  exact PolyTWitness.filter (f := fun (x : ClusterInput) (j : Nat) => ((predicateData x.1.1).getD j []).getD (axis x.1.1) 0 == x.2) hf (PolyTWitness.range (PolyTWitness.unary_of_length hp))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def remoteData_numbered : PolyTWitness remoteData := by
  let R := List Address × Nat × Nat × Selected
  let E := IncidenceData × Bool
  let h : PolyTWitness (fun p : R => p.2.2.2.filter fun e =>
      e.2 && ((p.1.getD e.1.1.2 []).getD p.2.1 0 == p.2.2.1)) := by
    let hv : PolyTWitness (fun p : R × E => (p.1.1.getD p.2.1.1.2 []).getD p.1.2.1 0) :=
      PolyTWitness.getD (PolyTWitness.getD PolyTWitness.id'.fst.fst PolyTWitness.id'.snd.fst.fst.snd (PolyTWitness.const [])) PolyTWitness.id'.fst.snd.fst (PolyTWitness.const 0)
    exact PolyTWitness.filter (f:=fun (p : R) (e : E) => e.2 && ((p.1.getD e.1.1.2 []).getD p.2.1 0 == p.2.2.1))
      (PolyTWitness.and' PolyTWitness.id'.snd.snd (PolyTWitness.beq' hv PolyTWitness.id'.fst.snd.snd.fst)) PolyTWitness.id'.snd.snd.snd
  let hv : PolyTWitness (fun x : ClusterInput => variableData x.1.1) := by unfold variableData; numbered_fun
  let ha : PolyTWitness (fun x : ClusterInput => axis x.1.1) := PolyTWitness.comp axis_numbered PolyTWitness.id'.fst.fst
  let hs : PolyTWitness (fun x : ClusterInput => selectedData x.1.1) := PolyTWitness.comp selectedData_numbered PolyTWitness.id'.fst.fst
  exact PolyTWitness.comp (g:=fun x : ClusterInput => (variableData x.1.1,axis x.1.1,x.2,selectedData x.1.1))
    h (PolyTWitness.prodMk hv (PolyTWitness.prodMk ha (PolyTWitness.prodMk PolyTWitness.id'.snd hs)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def checkInput_numbered : PolyTWitness checkInput := by
  let hx : PolyTWitness (fun x : LocalInput => x.1.1.1) := PolyTWitness.id'.fst.fst.fst
  let hd := PolyTWitness.comp data_numbered hx
  let hv : PolyTWitness (fun x : LocalInput => variableData x.1.1.1) := by unfold variableData; numbered_fun
  let hb := PolyTWitness.comp fullBits_numbered (PolyTWitness.prodMk hv assignmentPairs_numbered)
  exact PolyTWitness.prodMk (PolyTWitness.prodMk hd.snd.fst (PolyTWitness.prodMk (PolyTWitness.comp etaData_numbered hx)
    (PolyTWitness.prodMk (PolyTWitness.comp gammaData_numbered hx) (PolyTWitness.prodMk (PolyTWitness.comp axis_numbered hx)
      (PolyTWitness.prodMk PolyTWitness.id'.fst.snd hb))))) hd.snd.snd.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def localFactors_numbered : PolyTWitness localFactors := by
  unfold localFactors
  let hctx := PolyTWitness.comp linearContext_numbered (PolyTWitness.id'.fst : PolyTWitness (fun x : LocalInput × Nat => x.1))
  let hsel := PolyTWitness.comp selectedData_numbered (PolyTWitness.id'.fst.fst.fst.fst : PolyTWitness (fun x : LocalInput × Nat => x.1.1.1.1))
  exact PolyTWitness.map (f := fun (x : LocalInput) i => clauseData (linearContext x,selectedData x.1.1.1,i))
    (PolyTWitness.comp clauseData_numbered (PolyTWitness.prodMk hctx (PolyTWitness.prodMk hsel PolyTWitness.id'.snd))) (PolyTWitness.comp (g := fun x : LocalInput => x.1) rowData_numbered PolyTWitness.id'.fst)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def remoteFactorsData_numbered : PolyTWitness remoteFactorsData := by
  let R := LinearData × Selected
  let E := IncidenceData × Bool
  let h : PolyTWitness (fun p : R => p.2.map fun e => linearData (p.1,true,e.1)) :=
    PolyTWitness.map (f:=fun (p : R) (e : E) => linearData (p.1,true,e.1))
      (PolyTWitness.comp (g:=fun p : R × E => (p.1.1,true,p.2.1)) linearData_numbered
        (PolyTWitness.prodMk PolyTWitness.id'.fst.fst (PolyTWitness.prodMk (PolyTWitness.const true) PolyTWitness.id'.snd.fst))) PolyTWitness.id'.snd
  let hr : PolyTWitness (fun x : LocalInput => remoteData x.1) := PolyTWitness.comp remoteData_numbered PolyTWitness.id'.fst
  exact PolyTWitness.comp (g:=fun x : LocalInput => (linearContext x,remoteData x.1)) h (PolyTWitness.prodMk linearContext_numbered hr)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentResult_numbered : PolyTWitness assignmentResult := by
  let hc := PolyTWitness.comp checks_numbered checkInput_numbered
  let hf := PolyTWitness.append localFactors_numbered remoteFactorsData_numbered
  let hp : PolyTWitness (fun x : LocalInput => productData ((linearContext x).1,localFactors x ++ remoteFactorsData x)) :=
    PolyTWitness.comp (g:=fun x : LocalInput => ((linearContext x).1,localFactors x ++ remoteFactorsData x)) productData_numbered (PolyTWitness.prodMk linearContext_numbered.fst hf)
  exact PolyTWitness.cond' (PolyTWitness.comp (g:=fun p : LocalInput × TableData => p.1) hc PolyTWitness.id'.fst)
    (PolyTWitness.comp addData_numbered (PolyTWitness.prodMk PolyTWitness.id'.snd (PolyTWitness.comp (g := fun p : LocalInput × TableData => p.1) hp PolyTWitness.id'.fst))) PolyTWitness.id'.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentStep_numbered : PolyTWitness (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2) :=
  (PolyTWitness.comp assignmentResult_numbered (PolyTWitness.prodMk (PolyTWitness.prodMk PolyTWitness.id'.fst PolyTWitness.id'.snd.snd) PolyTWitness.id'.snd.fst)).congr
    (fun p => assignmentResult_eq (p.1,p.2.2) p.2.1)

end GIR.Complexity.PolyTAssignmentFactors
