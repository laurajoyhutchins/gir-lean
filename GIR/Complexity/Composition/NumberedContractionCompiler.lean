import GIR.Complexity.Composition.PolyTContractionCompiler
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Composition.NumberedDenseTraversal
import GIR.Complexity.Composition.NumberedContractionTable
import GIR.Complexity.Composition.NumberedDenseReadout
import GIR.Complexity.Composition.NumberedAdviceUnpack

/-! Numbered counterparts of the existing compiler certificates. -/
namespace GIR.Complexity.PolyTContractionRun
open Groundwork Groundwork.Stepped GIR.Algebra GIR.Geography GIR.RobustRetrieval
open PolyTDenseTraversal PolyTContractionTable PolyTPreparationRun
open PolyTOccupiedCopies PolyTIncidenceProduction PolyTSlotAllocation
open PolyTTraversal ProducerControl
open PolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def cap_numbered : PolyTWitness cap := by unfold cap; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def axis_numbered : PolyTWitness axis := by unfold axis; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def colors_numbered : PolyTWitness colors := by
  change PolyTWitness (fun p : ColorInput => p.1.1.1.1.1.1.1.1)
  numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def vars_numbered : PolyTWitness vars := by
  let hv : PolyTWitness (fun p : ClusterInput => variableData p.1.1) := by unfold variableData; numbered_fun
  let ha : PolyTWitness (fun p : ClusterInput => axis p.1.1) := PolyTWitness.comp axis_numbered (PolyTWitness.id'.fst.fst : PolyTWitness (fun p : ClusterInput => p.1.1))
  let hidx := PolyTWitness.range (PolyTWitness.unary_of_length hv)
  let hp : PolyTWitness (fun p : ClusterInput × Nat =>
      ((variableData p.1.1.1).getD p.2 []).getD (axis p.1.1.1) 0 == p.1.2) :=
    PolyTWitness.beq' (PolyTWitness.getD (PolyTWitness.getD (PolyTWitness.comp (g := fun p : ClusterInput × Nat => p.1) hv PolyTWitness.id'.fst) PolyTWitness.id'.snd (PolyTWitness.const []))
      (PolyTWitness.comp (g := fun p : ClusterInput × Nat => p.1) ha PolyTWitness.id'.fst) (PolyTWitness.const 0)) PolyTWitness.id'.fst.snd
  exact (PolyTWitness.filter (f := fun (p : ClusterInput) j => ((variableData p.1.1).getD j []).getD (axis p.1.1) 0 == p.2) hp hidx).congr variableIndices_eq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def maskStart_numbered : PolyTWitness (fun p : Nat × Nat => maskStart p.1 p.2) := by
  unfold maskStart; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def maskNext_numbered : PolyTWitness maskNextOption := by
  unfold maskNextOption cursorStart maskControlLive
  exact PolyTWitness.comp (f := fun c : MaskControl => if c.2.2.2.2 then some c else none) (by numbered_fun) maskControlNext_numbered

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def maskPayload_numbered : PolyTWitness maskPayload := by unfold maskPayload; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentStart_numbered : PolyTWitness assignmentStart := by
  unfold assignmentStart PolyTContextLoop.startWith
  let hn : PolyTWitness (fun x : ClusterInput => (vars x).length) := PolyTWitness.length vars_numbered
  let hs := PolyTWitness.comp maskStart_numbered (PolyTWitness.prodMk hn hn)
  exact PolyTWitness.optionMap (f:=fun (x : ClusterInput) c => (x,c)) (by numbered_fun) hs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentNext_numbered : PolyTWitness assignmentNext := by
  unfold assignmentNext PolyTContextLoop.nextWith
  exact PolyTWitness.optionMap (f:=fun (x : AssignmentCursor) c => (x.1,c)) (by numbered_fun)
    (PolyTWitness.comp maskNext_numbered PolyTWitness.id'.snd)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentPayload_numbered : PolyTWitness assignmentPayload := by
  unfold assignmentPayload
  exact PolyTWitness.comp maskPayload_numbered (PolyTWitness.id'.snd : PolyTWitness (fun p : AssignmentCursor => p.2))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentAdvance_numbered (hA : PolyTWitness (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) :
    PolyTWitness (fun p : TableData × AssignmentCursor × Option Mask => assignmentAdvance p.1 p.2.1 p.2.2) := by
  unfold assignmentAdvance
  let A := TableData × AssignmentCursor × Option Mask
  let harg : PolyTWitness (fun p : A × Mask => (p.1.2.1.1,p.1.1,p.2)) := by
    exact PolyTWitness.prodMk (PolyTWitness.id'.fst.snd.fst.fst : PolyTWitness (fun p : A × Mask => p.1.2.1.1))
      (PolyTWitness.prodMk PolyTWitness.id'.fst.fst PolyTWitness.id'.snd)
  let hupdate := PolyTWitness.comp (g:=fun p : A × Mask => (p.1.2.1.1,p.1.1,p.2)) hA harg
  exact PolyTWitness.optionElim (f := fun (p : TableData × AssignmentCursor × Option Mask) b => assignmentStep p.2.1.1 p.1 b)
    PolyTWitness.id'.snd.snd PolyTWitness.id'.fst
    hupdate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def weightStep_numbered : PolyTWitness (fun p : WeightState =>
    if p.2.1=0 then (Sum.inr (p.2.2.1,p.2.2.2,[]) : AllocationState)
    else .inl (p.1,p.2.1-1,(p.1+2)*p.2.2.1,p.2.2.1::p.2.2.2)) := by
  numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def fillStep_numbered : PolyTWitness (fun p : FillState =>
    if p.1=0 then (Sum.inr p : AllocationState) else .inr (p.1-1,p.2.1,0::p.2.2)) := by numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def colorStart_numbered : PolyTWitness colorStart := by
  unfold colorStart PolyTContextLoop.startWith
  let h : PolyTWitness axisStart := by unfold axisStart; numbered_fun
  exact PolyTWitness.optionMap (f:=fun (x : ColorInput) c => (x,c)) (by numbered_fun) (PolyTWitness.comp h colors_numbered)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def colorNext_numbered : PolyTWitness colorNext := by
  unfold colorNext PolyTContextLoop.nextWith
  let h : PolyTWitness (fun p : Nat × Nat => axisNext p.1 p.2) := by unfold axisNext; numbered_fun
  exact PolyTWitness.optionMap (f:=fun (x : ClusterInput) c => (x.1,c)) (by numbered_fun)
    (PolyTWitness.comp h (PolyTWitness.prodMk (PolyTWitness.comp colors_numbered PolyTWitness.id'.fst) PolyTWitness.id'.snd))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def colorAdvance_numbered : PolyTWitness (fun p : TableData × ClusterInput × TableData => colorAdvance p.1 p.2.1 p.2.2) := by
  unfold colorAdvance tableAlgebra algebra
  dsimp only
  exact PolyTWitness.comp PolyTDenseConvolution.convolution_numbered
    (PolyTWitness.prodMk (PolyTWitness.comp cap_numbered PolyTWitness.id'.snd.fst.fst.fst)
      (PolyTWitness.prodMk PolyTWitness.id'.snd.fst.fst.snd.fst (PolyTWitness.prodMk PolyTWitness.id'.fst PolyTWitness.id'.snd.snd)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def colorInitial_numbered : PolyTWitness colorInitial := by
  unfold colorInitial tableAlgebra algebra
  change PolyTWitness (fun x : ColorInput => scalar (axis x.1) (2*x.1.1.1.1.1.1.1.2.1) 1 x.2.2)
  exact PolyTWitness.comp scalar_numbered (PolyTWitness.prodMk (PolyTWitness.comp axis_numbered PolyTWitness.id'.fst)
    (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (PolyTWitness.const 1) PolyTWitness.id'.snd.snd)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def readout_numbered : PolyTWitness readout := by
  unfold readout
  let h := PolyTWitness.comp PolyTDenseReadout.ownedSuffix_numbered
    (PolyTWitness.prodMk (PolyTWitness.comp cap_numbered (PolyTWitness.id'.fst.fst : PolyTWitness (fun p : ColorInput × TableData => p.1.1)))
      (PolyTWitness.prodMk PolyTWitness.id'.snd (PolyTWitness.const (⟨0,0⟩ : GIR.Complexity.SignedTotals))))
  let hv : PolyTWitness (fun s : GIR.Complexity.SignedTotals => s.value) := by
    apply PolyTWitness.of_wd (show PolyTWitness (fun p : Nat × Nat => (p.1 : Int) - (p.2 : Int)) by numbered_fun)
      (fun s : GIR.Complexity.SignedTotals => (s.positive,s.negative))
    · intro s; rfl
    · intro s; rfl
  exact PolyTWitness.comp hv h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def cluster_numbered (hA : PolyTWitness (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) :
    IsPolyTWitness cluster := by
  unfold cluster
  exact IsPolyTWitness.foldWhile (IsPolyTWitness.ofFun assignmentPayload_numbered)
    assignmentStart_numbered assignmentNext_numbered (assignmentAdvance_numbered hA) (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def alloc_numbered : IsPolyTWitness alloc where
  enc := inferInstanceAs (Enc AllocationState)
  carried := inferInstanceAs (Carried AllocationState)
  init := inl' (prodMk cap_numbered (prodMk axis_numbered
    (prodMk (add cap_numbered (const 1)) (const []))))
  step := (sumCore weightStep_numbered fillStep_numbered).congr (fun s => by
    rcases s with ⟨c,n,k,ws⟩ | ⟨n,ws,z⟩ <;> rfl)
  out := by
    let h : PolyTWitness (fun p : FillState => if p.1=0 then some p.2 else none) := by numbered_fun
    exact (sumCore (const (none : Option Buffers) : PolyTWitness (fun _ : WeightState => none)) h).congr
      (fun s => by cases s <;> rfl)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def colorTable_numbered (hA : PolyTWitness (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) :
    IsPolyTWitness colorTable := by
  unfold colorTable
  exact IsPolyTWitness.foldWhile (cluster_numbered hA)
    colorStart_numbered colorNext_numbered colorAdvance_numbered colorInitial_numbered

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def bind_numbered {α β γ : Type} [Enc α] [Enc β] [Enc γ] [HasSize α] [Carried α]
    (M : Stepped α β) (N : Stepped (α × β) γ)
    (m : IsPolyTWitness M) (n : IsPolyTWitness N) : IsPolyTWitness (bind M N) := by
  letI : Enc M.σ := m.enc
  letI : Carried M.σ := m.carried
  letI : Enc N.σ := n.enc
  letI : Carried N.σ := n.carried
  refine { enc := inferInstanceAs (Enc ((α × M.σ) ⊕ N.σ)), carried := inferInstanceAs (Carried ((α × M.σ) ⊕ N.σ)), init := inl' (prodMk id' m.init), step := ?_, out := ?_ }
  · let hno : PolyTWitness (fun p : α × M.σ => (Sum.inl (p.1,M.step p.2) : (α × M.σ) ⊕ N.σ)) :=
      inl' (prodMk id'.fst (comp m.step id'.snd))
    let hyes : PolyTWitness (fun p : (α × M.σ) × β => (Sum.inr (N.init (p.1.1,p.2)) : (α × M.σ) ⊕ N.σ)) :=
      inr' (comp n.init (prodMk id'.fst.fst id'.snd))
    let hleft := optionElim (f:=fun (p : α × M.σ) b => (Sum.inr (N.init (p.1,b)) : (α × M.σ) ⊕ N.σ))
      (comp m.out id'.snd) hno hyes
    exact (sumCore hleft (inr' n.step)).congr (fun s => by
      rcases s with p | q
      · simp only [Sum.elim_inl, Stepped.bind]
        cases M.out p.2 <;> rfl
      · rfl)
  · exact (sumCore (const (none : Option γ) : PolyTWitness (fun _ : α × M.σ => none)) n.out).congr
      (fun s => by cases s <;> rfl)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def contraction_numbered (hA : PolyTWitness (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) :
    IsPolyTWitness machine :=
  bind_numbered alloc afterAlloc alloc_numbered
    (bind_numbered colorTable (ofFun readout) (colorTable_numbered hA) (IsPolyTWitness.ofFun readout_numbered))


end GIR.Complexity.PolyTContractionRun
