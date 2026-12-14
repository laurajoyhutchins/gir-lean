import GIR.Complexity.Composition.PolyTContractionRun
import GIR.Complexity.Geography.PolyTAdviceUnpack
import GIR.Complexity.Composition.PolyTWitnessDerived

/-! Compiler closure for the concrete contraction. No new execution semantics.
The last transition premise is the actual local assignment update. -/
namespace GIR.Complexity.PolyTContractionRun
open Groundwork Groundwork.Stepped GIR.Algebra GIR.Geography GIR.RobustRetrieval
open PolyTDenseTraversal PolyTContractionTable PolyTPreparationRun
open PolyTOccupiedCopies PolyTIncidenceProduction PolyTSlotAllocation
open PolyTTraversal ProducerControl
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev AssignmentInput := ClusterInput × TableData × Mask

set_option maxHeartbeats 8000000 in
def cap_numbered : PolyTWitness cap := by unfold cap; numbered_fun

theorem cap_poly : PolyT cap := cap_numbered.toPolyT

set_option maxHeartbeats 8000000 in
def axis_numbered : PolyTWitness axis := by unfold axis; numbered_fun

theorem axis_poly : PolyT axis := axis_numbered.toPolyT

private theorem colors_poly : PolyT colors := by
  change PolyT (fun p : ColorInput => p.1.1.1.1.1.1.1.1)
  fun_prop

/-- Avoid structures and opaque Scheme fields in the compiler: all color
and variable queries project the actual encoded placement. -/
def variableData (x : ContractInput) : List Address := x.1.1.1.1.1.1.2.2.1

def variableIndices (x : ClusterInput) : List Nat :=
  (List.range (variableData x.1.1).length).filter fun j =>
    ((variableData x.1.1).getD j []).getD (axis x.1.1) 0 == x.2

theorem variableIndices_eq (x : ClusterInput) : variableIndices x = vars x := by
  unfold variableIndices vars scheme scanView prepared preparedView decodePrepared decodePlacement variableData
  simp only [List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  rfl

/-- Select indices of addresses with a prescribed coordinate, charging the
finite enumeration by the encoded address-list length. -/
theorem indicesAt_poly {α : Type} [Enc α] {addresses : α → List (List Nat)}
    {axis color : α → Nat} (ha : PolyT addresses) (hi : PolyT axis) (hc : PolyT color) :
    PolyT (fun x => (List.range (addresses x).length).filter fun j =>
      ((addresses x).getD j []).getD (axis x) 0 == color x) := by
  exact PolyT.filter
    (f := fun (x : α) j => ((addresses x).getD j []).getD (axis x) 0 == color x)
    (PolyT.beq' (PolyT.getD (PolyT.getD (PolyT.comp ha PolyT.id'.fst) PolyT.id'.snd (PolyT.const []))
      (PolyT.comp hi PolyT.id'.fst) (PolyT.const 0)) (PolyT.comp hc PolyT.id'.fst))
    (PolyT.range (Unary.of_length ha))

set_option maxHeartbeats 8000000 in
def vars_numbered : PolyTWitness vars := by
  let hv : PolyTWitness (fun p : ClusterInput => variableData p.1.1) := by unfold variableData; numbered_fun
  let ha : PolyTWitness (fun p : ClusterInput => axis p.1.1) := PolyTWitness.comp axis_numbered (PolyTWitness.id'.fst.fst : PolyTWitness (fun p : ClusterInput => p.1.1))
  let hidx := PolyTWitness.range (PolyTWitness.unary_of_length hv)
  let hp : PolyTWitness (fun p : ClusterInput × Nat =>
      ((variableData p.1.1.1).getD p.2 []).getD (axis p.1.1.1) 0 == p.1.2) :=
    PolyTWitness.beq' (PolyTWitness.getD (PolyTWitness.getD (PolyTWitness.comp (g := fun p : ClusterInput × Nat => p.1) hv PolyTWitness.id'.fst) PolyTWitness.id'.snd (PolyTWitness.const []))
      (PolyTWitness.comp (g := fun p : ClusterInput × Nat => p.1) ha PolyTWitness.id'.fst) (PolyTWitness.const 0)) PolyTWitness.id'.fst.snd
  exact (PolyTWitness.filter (f := fun (p : ClusterInput) j => ((variableData p.1.1).getD j []).getD (axis p.1.1) 0 == p.2) hp hidx).congr variableIndices_eq

theorem vars_poly : PolyT vars := vars_numbered.toPolyT

private theorem maskStart_poly : PolyT (fun p : Nat × Nat => maskStart p.1 p.2) := by
  unfold maskStart; fun_prop
private theorem maskNext_poly : PolyT maskNextOption := by
  unfold maskNextOption cursorStart maskControlLive
  exact PolyT.comp (f := fun c : MaskControl => if c.2.2.2.2 then some c else none) (by fun_prop) maskControlNext_poly
private theorem maskPayload_poly : PolyT maskPayload := by unfold maskPayload; fun_prop

theorem assignmentStart_poly : PolyT assignmentStart := by
  unfold assignmentStart PolyTContextLoop.startWith
  have hn : PolyT (fun x : ClusterInput => (vars x).length) := PolyT.length vars_poly
  have hs := PolyT.comp maskStart_poly (PolyT.prodMk hn hn)
  exact PolyT.optionMap (f:=fun (x : ClusterInput) c => (x,c)) (by fun_prop) hs

theorem assignmentNext_poly : PolyT assignmentNext := by
  unfold assignmentNext PolyTContextLoop.nextWith
  exact PolyT.optionMap (f:=fun (x : AssignmentCursor) c => (x.1,c)) (by fun_prop)
    (PolyT.comp maskNext_poly PolyT.id'.snd)

theorem assignmentPayload_poly : PolyT assignmentPayload := by
  unfold assignmentPayload
  exact PolyT.comp maskPayload_poly (PolyT.id'.snd : PolyT (fun p : AssignmentCursor => p.2))

theorem assignmentAdvance_poly (hA : PolyT (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) :
    PolyT (fun p : TableData × AssignmentCursor × Option Mask => assignmentAdvance p.1 p.2.1 p.2.2) := by
  unfold assignmentAdvance
  let A := TableData × AssignmentCursor × Option Mask
  have harg : PolyT (fun p : A × Mask => (p.1.2.1.1,p.1.1,p.2)) := by
    exact PolyT.prodMk (PolyT.id'.fst.snd.fst.fst : PolyT (fun p : A × Mask => p.1.2.1.1))
      (PolyT.prodMk PolyT.id'.fst.fst PolyT.id'.snd)
  have hupdate := PolyT.comp (g:=fun p : A × Mask => (p.1.2.1.1,p.1.1,p.2)) hA harg
  exact PolyT.optionElim (f := fun (p : TableData × AssignmentCursor × Option Mask) b => assignmentStep p.2.1.1 p.1 b)
    PolyT.id'.snd.snd PolyT.id'.fst
    hupdate

@[instance_reducible] noncomputable def clusterPoly (hA : PolyT (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) : IsPolyT cluster := by
  letI := IsPolyT.ofFun assignmentPayload_poly
  unfold cluster
  exact IsPolyT.foldWhile assignmentStart_poly assignmentNext_poly (assignmentAdvance_poly hA) (by fun_prop)

private theorem weightStep_poly : PolyT (fun p : WeightState =>
    if p.2.1=0 then (Sum.inr (p.2.2.1,p.2.2.2,[]) : AllocationState)
    else .inl (p.1,p.2.1-1,(p.1+2)*p.2.2.1,p.2.2.1::p.2.2.2)) := by
  fun_prop
private theorem fillStep_poly : PolyT (fun p : FillState =>
    if p.1=0 then (Sum.inr p : AllocationState) else .inr (p.1-1,p.2.1,0::p.2.2)) := by fun_prop

instance allocPoly : IsPolyT alloc where
  enc := inferInstanceAs (Enc AllocationState)
  carried := inferInstanceAs (Carried AllocationState)
  init := PolyT.inl' (PolyT.prodMk cap_poly (PolyT.prodMk axis_poly
    (PolyT.prodMk (PolyT.add cap_poly (PolyT.const 1)) (PolyT.const []))))
  step := by
    exact (PolyT.sumCore weightStep_poly fillStep_poly).congr (fun s => by
      rcases s with ⟨c,n,k,ws⟩ | ⟨n,ws,z⟩ <;> rfl)
  out := by
    have h : PolyT (fun p : FillState => if p.1=0 then some p.2 else none) := by fun_prop
    exact (PolyT.sumCore (PolyT.const (none : Option Buffers) : PolyT (fun _ : WeightState => none)) h).congr (fun s => by cases s <;> rfl)

private theorem colorStart_poly : PolyT colorStart := by
  unfold colorStart PolyTContextLoop.startWith
  have h : PolyT axisStart := by unfold axisStart; fun_prop
  exact PolyT.optionMap (f:=fun (x : ColorInput) c => (x,c)) (by fun_prop) (PolyT.comp h colors_poly)

private theorem colorNext_poly : PolyT colorNext := by
  unfold colorNext PolyTContextLoop.nextWith
  have h : PolyT (fun p : Nat × Nat => axisNext p.1 p.2) := by unfold axisNext; fun_prop
  exact PolyT.optionMap (f:=fun (x : ClusterInput) c => (x.1,c)) (by fun_prop)
    (PolyT.comp h (PolyT.prodMk (PolyT.comp colors_poly PolyT.id'.fst) PolyT.id'.snd))

private theorem colorAdvance_poly : PolyT (fun p : TableData × ClusterInput × TableData => colorAdvance p.1 p.2.1 p.2.2) := by
  unfold colorAdvance tableAlgebra algebra
  dsimp only
  exact PolyT.comp PolyTDenseConvolution.convolution_poly
    (PolyT.prodMk (PolyT.comp cap_poly PolyT.id'.snd.fst.fst.fst)
      (PolyT.prodMk PolyT.id'.snd.fst.fst.snd.fst (PolyT.prodMk PolyT.id'.fst PolyT.id'.snd.snd)))

private theorem colorInitial_poly : PolyT colorInitial := by
  unfold colorInitial tableAlgebra algebra
  change PolyT (fun x : ColorInput => scalar (axis x.1) (2*x.1.1.1.1.1.1.1.2.1) 1 x.2.2)
  exact PolyT.comp scalar_poly (PolyT.prodMk (PolyT.comp axis_poly PolyT.id'.fst)
    (PolyT.prodMk (by fun_prop) (PolyT.prodMk (PolyT.const 1) PolyT.id'.snd.snd)))

@[instance_reducible] noncomputable def colorTablePoly (hA : PolyT (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) : IsPolyT colorTable := by
  letI := clusterPoly hA
  unfold colorTable
  exact IsPolyT.foldWhile colorStart_poly colorNext_poly colorAdvance_poly colorInitial_poly

private theorem readout_poly : PolyT readout := by
  unfold readout
  have h := PolyT.comp PolyTDenseReadout.ownedSuffix_poly
    (PolyT.prodMk (PolyT.comp cap_poly (PolyT.id'.fst.fst : PolyT (fun p : ColorInput × TableData => p.1.1)))
      (PolyT.prodMk PolyT.id'.snd (PolyT.const (⟨0,0⟩ : GIR.Complexity.SignedTotals))))
  have hv : PolyT (fun s : GIR.Complexity.SignedTotals => s.value) := by
    apply PolyT.of_wd (show PolyT (fun p : Nat × Nat => (p.1 : Int) - (p.2 : Int)) by fun_prop)
      (fun s : GIR.Complexity.SignedTotals => (s.positive,s.negative))
    · intro s; rfl
    · intro s; rfl
  exact PolyT.comp hv h

/-- Compile the compiler's existing `bind`, retaining the original context
and not allocating any data-dependent program. -/
@[instance_reducible] noncomputable def bindPoly {α β γ : Type} [Enc α] [Enc β] [Enc γ] [HasSize α] [Carried α]
    (M : Stepped α β) (N : Stepped (α × β) γ) [IsPolyT M] [IsPolyT N] : IsPolyT (bind M N) where
  enc := inferInstanceAs (Enc ((α × M.σ) ⊕ N.σ))
  carried := inferInstanceAs (Carried ((α × M.σ) ⊕ N.σ))
  init := PolyT.inl' (PolyT.prodMk PolyT.id' (IsPolyT.init (M:=M)))
  step := by
    have hno : PolyT (fun p : α × M.σ => (Sum.inl (p.1,M.step p.2) : (α × M.σ) ⊕ N.σ)) :=
      PolyT.inl' (PolyT.prodMk PolyT.id'.fst (PolyT.comp (IsPolyT.step (M:=M)) PolyT.id'.snd))
    have hyes : PolyT (fun p : (α × M.σ) × β => (Sum.inr (N.init (p.1.1,p.2)) : (α × M.σ) ⊕ N.σ)) :=
      PolyT.inr' (PolyT.comp (IsPolyT.init (M:=N)) (PolyT.prodMk PolyT.id'.fst.fst PolyT.id'.snd))
    have hleft := PolyT.optionElim (f:=fun (p : α × M.σ) b => (Sum.inr (N.init (p.1,b)) : (α × M.σ) ⊕ N.σ))
      (PolyT.comp (IsPolyT.out (M:=M)) PolyT.id'.snd) hno hyes
    exact (PolyT.sumCore hleft (PolyT.inr' (IsPolyT.step (M:=N)))).congr (fun s => by
      rcases s with p | q
      · simp only [Sum.elim_inl, Stepped.bind]
        cases M.out p.2 <;> rfl
      · rfl)
  out := (PolyT.sumCore (PolyT.const (none : Option γ) : PolyT (fun _ : α × M.σ => none)) (IsPolyT.out (M:=N))).congr (fun s => by cases s <;> rfl)

/-- The sole remaining local compiler premise is the assignment update,
not the allocator, cursor, outer multiplication, or signed readout. -/
@[instance_reducible] noncomputable def machinePoly (hA : PolyT (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) : IsPolyT machine := by
  letI := colorTablePoly hA
  letI := IsPolyT.ofFun readout_poly
  letI : IsPolyT afterAlloc := bindPoly colorTable (ofFun readout)
  exact bindPoly alloc afterAlloc

#print axioms allocPoly
#print axioms clusterPoly
#print axioms colorTablePoly
#print axioms machinePoly
end GIR.Complexity.PolyTContractionRun
