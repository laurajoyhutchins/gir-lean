import GIR.Complexity.Composition.PolyTAssignmentChecks
import GIR.Complexity.Composition.PolyTDenseTraversalCompiler

/-! Discharge the actual assignment transition premise of the existing
contraction compiler. All tuple views are computed from the same input. -/
namespace GIR.Complexity.PolyTAssignmentFactors
open Groundwork Groundwork.Stepped GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTContractionRun PolyTContractionTable PolyTIncidenceProduction PolyTOccupiedCopies
open PolyTPreparationRun PolyTDenseTraversal
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

abbrev LocalInput := ClusterInput × Mask

def data (x : ContractInput) : PreparedData := x.1.1.1.1.1
private theorem data_poly : PolyT data := by unfold data; exact PolyT.id'.fst.fst.fst.fst.fst

def unpackData (p : PreparedData × List Nat) : Hints :=
  unpack p.1.2.1.length p.1.2.2.1.length (p.2.map Int.ofNat)
private theorem unpackData_poly : PolyT unpackData := by
  unfold unpackData
  have h : PolyT (fun p : PreparedData × List Nat => p.2.map Int.ofNat) :=
    PolyT.map (f := fun (_ : PreparedData × List Nat) (j : Nat) => Int.ofNat j) (PolyT.natCast (PolyT.id'.snd : PolyT (fun p : (PreparedData × List Nat) × Nat => p.2))) PolyT.id'.snd
  exact PolyT.comp PolyTAdviceUnpack.unpack_from_keys_poly
    (PolyT.prodMk PolyT.id'.fst.snd.fst (PolyT.prodMk PolyT.id'.fst.snd.snd.fst h))

def etaData (x : ContractInput) : Hints := unpackData (data x,x.1.1.1.2)
def gammaData (x : ContractInput) : Hints := unpackData (data x,x.1.2)
private theorem etaData_poly : PolyT etaData :=
  PolyT.comp (g := fun x : ContractInput => (data x,x.1.1.1.2)) unpackData_poly (PolyT.prodMk data_poly PolyT.id'.fst.fst.fst.snd)
private theorem gammaData_poly : PolyT gammaData :=
  PolyT.comp (g := fun x : ContractInput => (data x,x.1.2)) unpackData_poly (PolyT.prodMk data_poly PolyT.id'.fst.snd)
private theorem etaData_eq (x : ContractInput) : etaData x = eta x := by
  unfold etaData unpackData eta scheme scanView prepared preparedView decodePrepared data
  simp
private theorem gammaData_eq (x : ContractInput) : gammaData x = gamma x := by
  unfold gammaData unpackData gamma scheme scanView prepared preparedView decodePrepared data
  simp

def algebraData (x : ClusterInput) : AlgebraData :=
  (cap x.1.1,axis x.1.1,2*(data x.1.1).1.2.1,x.1.2.1,x.1.2.2)
private theorem algebraData_poly : PolyT algebraData := by
  unfold algebraData
  have hx : PolyT (fun x : ClusterInput => x.1.1) := PolyT.id'.fst.fst
  have hw := PolyT.mul (PolyT.const 2) (PolyT.comp data_poly hx).fst.snd.fst
  exact PolyT.prodMk (PolyT.comp cap_poly hx) (PolyT.prodMk (PolyT.comp axis_poly hx)
    (PolyT.prodMk hw PolyT.id'.fst.snd))

def assignmentPairs (x : LocalInput) : Assignment := (vars x.1).zip x.2
private theorem assignmentPairs_poly : PolyT assignmentPairs :=
  PolyT.zip (PolyT.comp vars_poly PolyT.id'.fst) PolyT.id'.snd

def linearContext (x : LocalInput) : LinearData :=
  (algebraData x.1,(data x.1.1.1).2.1,etaData x.1.1.1,assignmentPairs x)
private theorem linearContext_poly : PolyT linearContext := by
  have hx : PolyT (fun x : LocalInput => x.1.1.1) := PolyT.id'.fst.fst.fst
  exact PolyT.prodMk (PolyT.comp algebraData_poly PolyT.id'.fst)
    (PolyT.prodMk (PolyT.comp data_poly hx).snd.fst (PolyT.prodMk (PolyT.comp etaData_poly hx) assignmentPairs_poly))
private theorem compatible_context (x : LocalInput) : Compatible (linearContext x) (scheme x.1.1.1) := by
  constructor
  · rfl
  · intro i
    refine ⟨rfl,rfl,rfl,?_⟩
    unfold linearContext scheme scanView prepared decodePrepared decodeIncidence PolyTAdviceConstant.callback data
    simp only [List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD]
    rfl

def selectedData (x : ContractInput) : Selected := (data x).2.2.2.1.zip x.2
private theorem selectedData_poly : PolyT selectedData :=
  PolyT.zip data_poly.snd.snd.snd.fst PolyT.id'.snd
private theorem selectedData_eq (x : ContractInput) : (selectedData x).map decodeSelected = selected x := by
  unfold selectedData selected scheme scanView prepared preparedView decodePrepared data
  rw [List.zip_map_left]
  rfl

def predicateData (x : ContractInput) : List Address := (data x).1.2.2.2.1
private theorem predicateData_poly : PolyT predicateData := data_poly.fst.snd.snd.snd.fst

def rowData (x : ClusterInput) : List Nat :=
  (List.range (predicateData x.1.1).length).filter fun j =>
    ((predicateData x.1.1).getD j []).getD (axis x.1.1) 0 == x.2
private theorem rowData_poly : PolyT rowData := by
  have hp : PolyT (fun x : ClusterInput => predicateData x.1.1) := PolyT.comp predicateData_poly PolyT.id'.fst.fst
  have ha : PolyT (fun x : ClusterInput => axis x.1.1) := PolyT.comp axis_poly PolyT.id'.fst.fst
  have hf : PolyT (fun p : ClusterInput × Nat => ((predicateData p.1.1.1).getD p.2 []).getD (axis p.1.1.1) 0 == p.1.2) :=
    PolyT.beq' (PolyT.getD (PolyT.getD (PolyT.comp (g := fun p : ClusterInput × Nat => p.1) hp PolyT.id'.fst) PolyT.id'.snd (PolyT.const []))
      (PolyT.comp (g := fun p : ClusterInput × Nat => p.1) ha PolyT.id'.fst) (PolyT.const 0)) PolyT.id'.fst.snd
  exact PolyT.filter (f := fun (x : ClusterInput) (j : Nat) => ((predicateData x.1.1).getD j []).getD (axis x.1.1) 0 == x.2) hf (PolyT.range (Unary.of_length hp))
private theorem rowData_eq (x : ClusterInput) : rowData x = rows x := by
  unfold rowData rows predicateData data scheme scanView prepared preparedView decodePrepared decodePlacement
  simp only [List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  rfl

def remoteData (x : ClusterInput) : Selected := (selectedData x.1.1).filter fun e =>
  e.2 && ((variableData x.1.1).getD e.1.1.2 []).getD (axis x.1.1) 0 == x.2
private theorem remoteData_poly : PolyT remoteData := by
  let R := List Address × Nat × Nat × Selected
  let E := IncidenceData × Bool
  have h : PolyT (fun p : R => p.2.2.2.filter fun e =>
      e.2 && ((p.1.getD e.1.1.2 []).getD p.2.1 0 == p.2.2.1)) := by
    have hv : PolyT (fun p : R × E => (p.1.1.getD p.2.1.1.2 []).getD p.1.2.1 0) :=
      PolyT.getD (PolyT.getD PolyT.id'.fst.fst PolyT.id'.snd.fst.fst.snd (PolyT.const [])) PolyT.id'.fst.snd.fst (PolyT.const 0)
    exact PolyT.filter (f:=fun (p : R) (e : E) => e.2 && ((p.1.getD e.1.1.2 []).getD p.2.1 0 == p.2.2.1))
      (PolyT.and' PolyT.id'.snd.snd (PolyT.beq' hv PolyT.id'.fst.snd.snd.fst)) PolyT.id'.snd.snd.snd
  have hv : PolyT (fun x : ClusterInput => variableData x.1.1) := by unfold variableData; fun_prop
  have ha : PolyT (fun x : ClusterInput => axis x.1.1) := PolyT.comp axis_poly PolyT.id'.fst.fst
  have hs : PolyT (fun x : ClusterInput => selectedData x.1.1) := PolyT.comp selectedData_poly PolyT.id'.fst.fst
  exact PolyT.comp (g:=fun x : ClusterInput => (variableData x.1.1,axis x.1.1,x.2,selectedData x.1.1))
    h (PolyT.prodMk hv (PolyT.prodMk ha (PolyT.prodMk PolyT.id'.snd hs)))
private theorem remoteData_eq (x : ClusterInput) : (remoteData x).map decodeSelected = remotes x := by
  unfold remotes
  rw [← selectedData_eq,List.filter_map]
  unfold remoteData
  congr 1
  apply List.filter_congr
  intro e _
  unfold scheme scanView prepared preparedView decodePrepared decodePlacement variableData decodeSelected decodeIncidence
  simp only [Function.comp_def,List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  rfl

def checkInput (x : LocalInput) : ChecksInput :=
  let a := x.1.1.1
  (((data a).2.1,etaData a,gammaData a,axis a,x.1.2,fullBits (variableData a,assignmentPairs x)),(data a).2.2.1)
private theorem checkInput_poly : PolyT checkInput := by
  have hx : PolyT (fun x : LocalInput => x.1.1.1) := PolyT.id'.fst.fst.fst
  have hd := PolyT.comp data_poly hx
  have hv : PolyT (fun x : LocalInput => variableData x.1.1.1) := by unfold variableData; fun_prop
  have hb := PolyT.comp fullBits_poly (PolyT.prodMk hv assignmentPairs_poly)
  exact PolyT.prodMk (PolyT.prodMk hd.snd.fst (PolyT.prodMk (PolyT.comp etaData_poly hx)
    (PolyT.prodMk (PolyT.comp gammaData_poly hx) (PolyT.prodMk (PolyT.comp axis_poly hx)
      (PolyT.prodMk PolyT.id'.fst.snd hb))))) hd.snd.snd.fst
private theorem checkInput_eq (x : LocalInput) : checks (checkInput x) =
    (scheme x.1.1.1).localChecks (eta x.1.1.1) (gamma x.1.1.1) (axis x.1.1.1) x.1.2
      (fun j => assigned (assignmentPairs x,j)) := by
  have h := checks_eq (checkInput x).1 (checkInput x).2 (prepared x.1.1.1) rfl rfl
  rw [h]
  have hb : ∀ q ∈ assignmentPairs x, q.1 < (variableData x.1.1.1).length := by
    intro q hq
    have hm := (List.of_mem_zip hq).1
    rw [← variableIndices_eq] at hm
    exact List.mem_range.mp (List.mem_filter.mp hm).1
  have hf : (fun j => (fullBits (variableData x.1.1.1,assignmentPairs x)).getD j false) =
      (fun j => assigned (assignmentPairs x,j)) := by
    funext j
    exact fullBits_lookup _ hb j
  change localChecks (prepared x.1.1.1) (etaData x.1.1.1) (gammaData x.1.1.1) (axis x.1.1.1) x.1.2 (fun j => (fullBits (variableData x.1.1.1,assignmentPairs x)).getD j false) = _
  rw [etaData_eq,gammaData_eq,hf]
  rfl

def localFactors (x : LocalInput) : List TableData :=
  (rowData x.1).map fun i => clauseData (linearContext x,selectedData x.1.1.1,i)
private theorem localFactors_poly : PolyT localFactors := by
  unfold localFactors
  have hctx := PolyT.comp linearContext_poly (PolyT.id'.fst : PolyT (fun x : LocalInput × Nat => x.1))
  have hsel := PolyT.comp selectedData_poly (PolyT.id'.fst.fst.fst.fst : PolyT (fun x : LocalInput × Nat => x.1.1.1.1))
  exact PolyT.map (f := fun (x : LocalInput) i => clauseData (linearContext x,selectedData x.1.1.1,i))
    (PolyT.comp clauseData_poly (PolyT.prodMk hctx (PolyT.prodMk hsel PolyT.id'.snd))) (PolyT.comp (g := fun x : LocalInput => x.1) rowData_poly PolyT.id'.fst)

def remoteFactorsData (x : LocalInput) : List TableData :=
  (remoteData x.1).map fun e => linearData (linearContext x,true,e.1)
private theorem remoteFactorsData_poly : PolyT remoteFactorsData := by
  let R := LinearData × Selected
  let E := IncidenceData × Bool
  have h : PolyT (fun p : R => p.2.map fun e => linearData (p.1,true,e.1)) :=
    PolyT.map (f:=fun (p : R) (e : E) => linearData (p.1,true,e.1))
      (PolyT.comp (g:=fun p : R × E => (p.1.1,true,p.2.1)) linearData_poly
        (PolyT.prodMk PolyT.id'.fst.fst (PolyT.prodMk (PolyT.const true) PolyT.id'.snd.fst))) PolyT.id'.snd
  have hr : PolyT (fun x : LocalInput => remoteData x.1) := PolyT.comp remoteData_poly PolyT.id'.fst
  exact PolyT.comp (g:=fun x : LocalInput => (linearContext x,remoteData x.1)) h (PolyT.prodMk linearContext_poly hr)

def assignmentResult (p : LocalInput × TableData) : TableData :=
  bif checks (checkInput p.1) then PolyTContractionTable.add p.2
    (productData ((linearContext p.1).1,localFactors p.1 ++ remoteFactorsData p.1)) else p.2
private theorem assignmentResult_poly : PolyT assignmentResult := by
  have hc := PolyT.comp checks_poly checkInput_poly
  have hf := PolyT.append localFactors_poly remoteFactorsData_poly
  have hp : PolyT (fun x : LocalInput => productData ((linearContext x).1,localFactors x ++ remoteFactorsData x)) :=
    PolyT.comp (g:=fun x : LocalInput => ((linearContext x).1,localFactors x ++ remoteFactorsData x)) productData_poly (PolyT.prodMk linearContext_poly.fst hf)
  exact PolyT.cond' (PolyT.comp (g:=fun p : LocalInput × TableData => p.1) hc PolyT.id'.fst)
    (PolyT.comp addData_poly (PolyT.prodMk PolyT.id'.snd (PolyT.comp (g := fun p : LocalInput × TableData => p.1) hp PolyT.id'.fst))) PolyT.id'.snd

theorem assignmentResult_eq (x : LocalInput) (acc : TableData) :
    assignmentResult (x,acc) = assignmentStep x.1 acc x.2 := by
  have hcompat := compatible_context x
  have hlocal : localFactors x = (rows x.1).map fun i => clauseWith (tableAlgebra x.1.1) (scheme x.1.1.1)
      (eta x.1.1.1) (axis x.1.1.1) i (selected x.1.1.1) (fun j => assigned (assignmentPairs x,j)) := by
    unfold localFactors
    rw [rowData_eq]
    apply List.map_congr_left
    intro i _
    rw [clauseData_eq _ _ hcompat,selectedData_eq]
    change clauseWith _ _ (etaData x.1.1.1) _ _ _ _ = _
    rw [etaData_eq]
    rfl
  have hremote : remoteFactorsData x = (remotes x.1).map fun e => linearWith (tableAlgebra x.1.1) (scheme x.1.1.1)
      (eta x.1.1.1) (axis x.1.1.1) true e.1 (fun j => assigned (assignmentPairs x,j)) := by
    unfold remoteFactorsData
    rw [← remoteData_eq,List.map_map]
    apply List.map_congr_left
    intro e _
    have h := hcompat.2 e.1
    rw [linearData_eq _ _ _ _ hcompat.1 h.1 h.2.2.2]
    change linearWith _ _ (etaData x.1.1.1) _ _ _ _ = _
    rw [etaData_eq]
    rfl
  unfold assignmentResult assignmentStep clusterStepWith
  dsimp only
  rw [checkInput_eq,hlocal,hremote,productData_eq]
  change (bif _ then _ else _) = (if _ then _ else _)
  -- Both conditions are the same finite assignment observation.
  rw [Bool.cond_eq_ite]
  rfl

/-- The exact remaining premise of v7, now proved on all encoded inputs. -/
theorem assignmentStep_poly : PolyT (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2) :=
  (PolyT.comp assignmentResult_poly (PolyT.prodMk (PolyT.prodMk PolyT.id'.fst PolyT.id'.snd.snd) PolyT.id'.snd.fst)).congr
    (fun p => assignmentResult_eq (p.1,p.2.2) p.2.1)

@[instance_reducible] noncomputable def contractionCompiler : IsPolyT PolyTContractionRun.machine := machinePoly assignmentStep_poly
@[instance_reducible] noncomputable def preparedCounterCompiler : IsPolyT (PolyTDenseTraversal.body PolyTContractionRun.machine) := by
  letI := contractionCompiler
  exact PolyTDenseTraversal.bodyIsPolyT PolyTContractionRun.machine

#print axioms assignmentStep_poly
#print axioms assignmentResult_eq
#print axioms contractionCompiler
#print axioms preparedCounterCompiler
end GIR.Complexity.PolyTAssignmentFactors
