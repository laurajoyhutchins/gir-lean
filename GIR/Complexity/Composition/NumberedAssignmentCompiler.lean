import GIR.Complexity.Composition.PolyTAssignmentCompiler
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedAssignmentChecks
import GIR.Complexity.Composition.NumberedAdviceUnpack

/-! Numbered counterparts of the existing compiler certificates. -/
namespace GIR.Complexity.PolyTAssignmentFactors
open Groundwork Groundwork.Stepped GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTContractionRun PolyTContractionTable PolyTIncidenceProduction PolyTOccupiedCopies
open PolyTPreparationRun PolyTDenseTraversal
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def data_numbered : NumberedPolyTWitness data := by unfold data; exact NumberedPolyTWitness.id'.fst.fst.fst.fst.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def unpackData_numbered : NumberedPolyTWitness unpackData := by
  unfold unpackData
  let h : NumberedPolyTWitness (fun p : PreparedData × List Nat => p.2.map Int.ofNat) :=
    NumberedPolyTWitness.map (f := fun (_ : PreparedData × List Nat) (j : Nat) => Int.ofNat j) (NumberedPolyTWitness.natCast (NumberedPolyTWitness.id'.snd : NumberedPolyTWitness (fun p : (PreparedData × List Nat) × Nat => p.2))) NumberedPolyTWitness.id'.snd
  exact NumberedPolyTWitness.comp PolyTAdviceUnpack.unpack_from_keys_numbered
    (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.snd.fst (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.snd.snd.fst h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def etaData_numbered : NumberedPolyTWitness etaData :=
  NumberedPolyTWitness.comp (g := fun x : ContractInput => (data x,x.1.1.1.2)) unpackData_numbered (NumberedPolyTWitness.prodMk data_numbered NumberedPolyTWitness.id'.fst.fst.fst.snd)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def gammaData_numbered : NumberedPolyTWitness gammaData :=
  NumberedPolyTWitness.comp (g := fun x : ContractInput => (data x,x.1.2)) unpackData_numbered (NumberedPolyTWitness.prodMk data_numbered NumberedPolyTWitness.id'.fst.snd)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def algebraData_numbered : NumberedPolyTWitness algebraData := by
  unfold algebraData
  let hx : NumberedPolyTWitness (fun x : ClusterInput => x.1.1) := NumberedPolyTWitness.id'.fst.fst
  let hw := NumberedPolyTWitness.mul (NumberedPolyTWitness.const 2) (NumberedPolyTWitness.comp data_numbered hx).fst.snd.fst
  exact NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp cap_numbered hx) (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp axis_numbered hx)
    (NumberedPolyTWitness.prodMk hw NumberedPolyTWitness.id'.fst.snd))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentPairs_numbered : NumberedPolyTWitness assignmentPairs :=
  NumberedPolyTWitness.zip (NumberedPolyTWitness.comp vars_numbered NumberedPolyTWitness.id'.fst) NumberedPolyTWitness.id'.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def linearContext_numbered : NumberedPolyTWitness linearContext := by
  let hx : NumberedPolyTWitness (fun x : LocalInput => x.1.1.1) := NumberedPolyTWitness.id'.fst.fst.fst
  exact NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp algebraData_numbered NumberedPolyTWitness.id'.fst)
    (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp data_numbered hx).snd.fst (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp etaData_numbered hx) assignmentPairs_numbered))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def selectedData_numbered : NumberedPolyTWitness selectedData :=
  NumberedPolyTWitness.zip data_numbered.snd.snd.snd.fst NumberedPolyTWitness.id'.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def predicateData_numbered : NumberedPolyTWitness predicateData := data_numbered.fst.snd.snd.snd.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def rowData_numbered : NumberedPolyTWitness rowData := by
  let hp : NumberedPolyTWitness (fun x : ClusterInput => predicateData x.1.1) := NumberedPolyTWitness.comp predicateData_numbered NumberedPolyTWitness.id'.fst.fst
  let ha : NumberedPolyTWitness (fun x : ClusterInput => axis x.1.1) := NumberedPolyTWitness.comp axis_numbered NumberedPolyTWitness.id'.fst.fst
  let hf : NumberedPolyTWitness (fun p : ClusterInput × Nat => ((predicateData p.1.1.1).getD p.2 []).getD (axis p.1.1.1) 0 == p.1.2) :=
    NumberedPolyTWitness.beq' (NumberedPolyTWitness.getD (NumberedPolyTWitness.getD (NumberedPolyTWitness.comp (g := fun p : ClusterInput × Nat => p.1) hp NumberedPolyTWitness.id'.fst) NumberedPolyTWitness.id'.snd (NumberedPolyTWitness.const []))
      (NumberedPolyTWitness.comp (g := fun p : ClusterInput × Nat => p.1) ha NumberedPolyTWitness.id'.fst) (NumberedPolyTWitness.const 0)) NumberedPolyTWitness.id'.fst.snd
  exact NumberedPolyTWitness.filter (f := fun (x : ClusterInput) (j : Nat) => ((predicateData x.1.1).getD j []).getD (axis x.1.1) 0 == x.2) hf (NumberedPolyTWitness.range (NumberedPolyTWitness.unary_of_length hp))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def remoteData_numbered : NumberedPolyTWitness remoteData := by
  let R := List Address × Nat × Nat × Selected
  let E := IncidenceData × Bool
  let h : NumberedPolyTWitness (fun p : R => p.2.2.2.filter fun e =>
      e.2 && ((p.1.getD e.1.1.2 []).getD p.2.1 0 == p.2.2.1)) := by
    let hv : NumberedPolyTWitness (fun p : R × E => (p.1.1.getD p.2.1.1.2 []).getD p.1.2.1 0) :=
      NumberedPolyTWitness.getD (NumberedPolyTWitness.getD NumberedPolyTWitness.id'.fst.fst NumberedPolyTWitness.id'.snd.fst.fst.snd (NumberedPolyTWitness.const [])) NumberedPolyTWitness.id'.fst.snd.fst (NumberedPolyTWitness.const 0)
    exact NumberedPolyTWitness.filter (f:=fun (p : R) (e : E) => e.2 && ((p.1.getD e.1.1.2 []).getD p.2.1 0 == p.2.2.1))
      (NumberedPolyTWitness.and' NumberedPolyTWitness.id'.snd.snd (NumberedPolyTWitness.beq' hv NumberedPolyTWitness.id'.fst.snd.snd.fst)) NumberedPolyTWitness.id'.snd.snd.snd
  let hv : NumberedPolyTWitness (fun x : ClusterInput => variableData x.1.1) := by unfold variableData; numbered_fun
  let ha : NumberedPolyTWitness (fun x : ClusterInput => axis x.1.1) := NumberedPolyTWitness.comp axis_numbered NumberedPolyTWitness.id'.fst.fst
  let hs : NumberedPolyTWitness (fun x : ClusterInput => selectedData x.1.1) := NumberedPolyTWitness.comp selectedData_numbered NumberedPolyTWitness.id'.fst.fst
  exact NumberedPolyTWitness.comp (g:=fun x : ClusterInput => (variableData x.1.1,axis x.1.1,x.2,selectedData x.1.1))
    h (NumberedPolyTWitness.prodMk hv (NumberedPolyTWitness.prodMk ha (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd hs)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def checkInput_numbered : NumberedPolyTWitness checkInput := by
  let hx : NumberedPolyTWitness (fun x : LocalInput => x.1.1.1) := NumberedPolyTWitness.id'.fst.fst.fst
  let hd := NumberedPolyTWitness.comp data_numbered hx
  let hv : NumberedPolyTWitness (fun x : LocalInput => variableData x.1.1.1) := by unfold variableData; numbered_fun
  let hb := NumberedPolyTWitness.comp fullBits_numbered (NumberedPolyTWitness.prodMk hv assignmentPairs_numbered)
  exact NumberedPolyTWitness.prodMk (NumberedPolyTWitness.prodMk hd.snd.fst (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp etaData_numbered hx)
    (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp gammaData_numbered hx) (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp axis_numbered hx)
      (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.snd hb))))) hd.snd.snd.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def localFactors_numbered : NumberedPolyTWitness localFactors := by
  unfold localFactors
  let hctx := NumberedPolyTWitness.comp linearContext_numbered (NumberedPolyTWitness.id'.fst : NumberedPolyTWitness (fun x : LocalInput × Nat => x.1))
  let hsel := NumberedPolyTWitness.comp selectedData_numbered (NumberedPolyTWitness.id'.fst.fst.fst.fst : NumberedPolyTWitness (fun x : LocalInput × Nat => x.1.1.1.1))
  exact NumberedPolyTWitness.map (f := fun (x : LocalInput) i => clauseData (linearContext x,selectedData x.1.1.1,i))
    (NumberedPolyTWitness.comp clauseData_numbered (NumberedPolyTWitness.prodMk hctx (NumberedPolyTWitness.prodMk hsel NumberedPolyTWitness.id'.snd))) (NumberedPolyTWitness.comp (g := fun x : LocalInput => x.1) rowData_numbered NumberedPolyTWitness.id'.fst)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def remoteFactorsData_numbered : NumberedPolyTWitness remoteFactorsData := by
  let R := LinearData × Selected
  let E := IncidenceData × Bool
  let h : NumberedPolyTWitness (fun p : R => p.2.map fun e => linearData (p.1,true,e.1)) :=
    NumberedPolyTWitness.map (f:=fun (p : R) (e : E) => linearData (p.1,true,e.1))
      (NumberedPolyTWitness.comp (g:=fun p : R × E => (p.1.1,true,p.2.1)) linearData_numbered
        (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.fst (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const true) NumberedPolyTWitness.id'.snd.fst))) NumberedPolyTWitness.id'.snd
  let hr : NumberedPolyTWitness (fun x : LocalInput => remoteData x.1) := NumberedPolyTWitness.comp remoteData_numbered NumberedPolyTWitness.id'.fst
  exact NumberedPolyTWitness.comp (g:=fun x : LocalInput => (linearContext x,remoteData x.1)) h (NumberedPolyTWitness.prodMk linearContext_numbered hr)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentResult_numbered : NumberedPolyTWitness assignmentResult := by
  let hc := NumberedPolyTWitness.comp checks_numbered checkInput_numbered
  let hf := NumberedPolyTWitness.append localFactors_numbered remoteFactorsData_numbered
  let hp : NumberedPolyTWitness (fun x : LocalInput => productData ((linearContext x).1,localFactors x ++ remoteFactorsData x)) :=
    NumberedPolyTWitness.comp (g:=fun x : LocalInput => ((linearContext x).1,localFactors x ++ remoteFactorsData x)) productData_numbered (NumberedPolyTWitness.prodMk linearContext_numbered.fst hf)
  exact NumberedPolyTWitness.cond' (NumberedPolyTWitness.comp (g:=fun p : LocalInput × TableData => p.1) hc NumberedPolyTWitness.id'.fst)
    (NumberedPolyTWitness.comp addData_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd (NumberedPolyTWitness.comp (g := fun p : LocalInput × TableData => p.1) hp NumberedPolyTWitness.id'.fst))) NumberedPolyTWitness.id'.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentStep_numbered : NumberedPolyTWitness (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2) :=
  (NumberedPolyTWitness.comp assignmentResult_numbered (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst NumberedPolyTWitness.id'.snd.snd) NumberedPolyTWitness.id'.snd.fst)).congr
    (fun p => assignmentResult_eq (p.1,p.2.2) p.2.1)

end GIR.Complexity.PolyTAssignmentFactors
