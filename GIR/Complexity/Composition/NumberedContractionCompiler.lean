import GIR.Complexity.Composition.PolyTContractionCompiler
import GIR.Complexity.Composition.NumberedWitnessDerived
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
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def cap_numbered : NumberedPolyTWitness cap := by unfold cap; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def axis_numbered : NumberedPolyTWitness axis := by unfold axis; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def colors_numbered : NumberedPolyTWitness colors := by
  change NumberedPolyTWitness (fun p : ColorInput => p.1.1.1.1.1.1.1.1)
  numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def vars_numbered : NumberedPolyTWitness vars := by
  let hv : NumberedPolyTWitness (fun p : ClusterInput => variableData p.1.1) := by unfold variableData; numbered_fun
  let ha : NumberedPolyTWitness (fun p : ClusterInput => axis p.1.1) := NumberedPolyTWitness.comp axis_numbered (NumberedPolyTWitness.id'.fst.fst : NumberedPolyTWitness (fun p : ClusterInput => p.1.1))
  let hidx := NumberedPolyTWitness.range (NumberedPolyTWitness.unary_of_length hv)
  let hp : NumberedPolyTWitness (fun p : ClusterInput × Nat =>
      ((variableData p.1.1.1).getD p.2 []).getD (axis p.1.1.1) 0 == p.1.2) :=
    NumberedPolyTWitness.beq' (NumberedPolyTWitness.getD (NumberedPolyTWitness.getD (NumberedPolyTWitness.comp (g := fun p : ClusterInput × Nat => p.1) hv NumberedPolyTWitness.id'.fst) NumberedPolyTWitness.id'.snd (NumberedPolyTWitness.const []))
      (NumberedPolyTWitness.comp (g := fun p : ClusterInput × Nat => p.1) ha NumberedPolyTWitness.id'.fst) (NumberedPolyTWitness.const 0)) NumberedPolyTWitness.id'.fst.snd
  exact (NumberedPolyTWitness.filter (f := fun (p : ClusterInput) j => ((variableData p.1.1).getD j []).getD (axis p.1.1) 0 == p.2) hp hidx).congr variableIndices_eq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def maskStart_numbered : NumberedPolyTWitness (fun p : Nat × Nat => maskStart p.1 p.2) := by
  unfold maskStart; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def maskNext_numbered : NumberedPolyTWitness maskNextOption := by
  unfold maskNextOption cursorStart maskControlLive
  exact NumberedPolyTWitness.comp (f := fun c : MaskControl => if c.2.2.2.2 then some c else none) (by numbered_fun) maskControlNext_numbered

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def maskPayload_numbered : NumberedPolyTWitness maskPayload := by unfold maskPayload; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentStart_numbered : NumberedPolyTWitness assignmentStart := by
  unfold assignmentStart PolyTContextLoop.startWith
  let hn : NumberedPolyTWitness (fun x : ClusterInput => (vars x).length) := NumberedPolyTWitness.length vars_numbered
  let hs := NumberedPolyTWitness.comp maskStart_numbered (NumberedPolyTWitness.prodMk hn hn)
  exact NumberedPolyTWitness.optionMap (f:=fun (x : ClusterInput) c => (x,c)) (by numbered_fun) hs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentNext_numbered : NumberedPolyTWitness assignmentNext := by
  unfold assignmentNext PolyTContextLoop.nextWith
  exact NumberedPolyTWitness.optionMap (f:=fun (x : AssignmentCursor) c => (x.1,c)) (by numbered_fun)
    (NumberedPolyTWitness.comp maskNext_numbered NumberedPolyTWitness.id'.snd)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentPayload_numbered : NumberedPolyTWitness assignmentPayload := by
  unfold assignmentPayload
  exact NumberedPolyTWitness.comp maskPayload_numbered (NumberedPolyTWitness.id'.snd : NumberedPolyTWitness (fun p : AssignmentCursor => p.2))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assignmentAdvance_numbered (hA : NumberedPolyTWitness (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) :
    NumberedPolyTWitness (fun p : TableData × AssignmentCursor × Option Mask => assignmentAdvance p.1 p.2.1 p.2.2) := by
  unfold assignmentAdvance
  let A := TableData × AssignmentCursor × Option Mask
  let harg : NumberedPolyTWitness (fun p : A × Mask => (p.1.2.1.1,p.1.1,p.2)) := by
    exact NumberedPolyTWitness.prodMk (NumberedPolyTWitness.id'.fst.snd.fst.fst : NumberedPolyTWitness (fun p : A × Mask => p.1.2.1.1))
      (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.fst NumberedPolyTWitness.id'.snd)
  let hupdate := NumberedPolyTWitness.comp (g:=fun p : A × Mask => (p.1.2.1.1,p.1.1,p.2)) hA harg
  exact NumberedPolyTWitness.optionElim (f := fun (p : TableData × AssignmentCursor × Option Mask) b => assignmentStep p.2.1.1 p.1 b)
    NumberedPolyTWitness.id'.snd.snd NumberedPolyTWitness.id'.fst
    hupdate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def weightStep_numbered : NumberedPolyTWitness (fun p : WeightState =>
    if p.2.1=0 then (Sum.inr (p.2.2.1,p.2.2.2,[]) : AllocationState)
    else .inl (p.1,p.2.1-1,(p.1+2)*p.2.2.1,p.2.2.1::p.2.2.2)) := by
  numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def fillStep_numbered : NumberedPolyTWitness (fun p : FillState =>
    if p.1=0 then (Sum.inr p : AllocationState) else .inr (p.1-1,p.2.1,0::p.2.2)) := by numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def colorStart_numbered : NumberedPolyTWitness colorStart := by
  unfold colorStart PolyTContextLoop.startWith
  let h : NumberedPolyTWitness axisStart := by unfold axisStart; numbered_fun
  exact NumberedPolyTWitness.optionMap (f:=fun (x : ColorInput) c => (x,c)) (by numbered_fun) (NumberedPolyTWitness.comp h colors_numbered)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def colorNext_numbered : NumberedPolyTWitness colorNext := by
  unfold colorNext PolyTContextLoop.nextWith
  let h : NumberedPolyTWitness (fun p : Nat × Nat => axisNext p.1 p.2) := by unfold axisNext; numbered_fun
  exact NumberedPolyTWitness.optionMap (f:=fun (x : ClusterInput) c => (x.1,c)) (by numbered_fun)
    (NumberedPolyTWitness.comp h (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp colors_numbered NumberedPolyTWitness.id'.fst) NumberedPolyTWitness.id'.snd))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def colorAdvance_numbered : NumberedPolyTWitness (fun p : TableData × ClusterInput × TableData => colorAdvance p.1 p.2.1 p.2.2) := by
  unfold colorAdvance tableAlgebra algebra
  dsimp only
  exact NumberedPolyTWitness.comp PolyTDenseConvolution.convolution_numbered
    (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp cap_numbered NumberedPolyTWitness.id'.snd.fst.fst.fst)
      (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd.fst.fst.snd.fst (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst NumberedPolyTWitness.id'.snd.snd)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def colorInitial_numbered : NumberedPolyTWitness colorInitial := by
  unfold colorInitial tableAlgebra algebra
  change NumberedPolyTWitness (fun x : ColorInput => scalar (axis x.1) (2*x.1.1.1.1.1.1.1.2.1) 1 x.2.2)
  exact NumberedPolyTWitness.comp scalar_numbered (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp axis_numbered NumberedPolyTWitness.id'.fst)
    (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const 1) NumberedPolyTWitness.id'.snd.snd)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def readout_numbered : NumberedPolyTWitness readout := by
  unfold readout
  let h := NumberedPolyTWitness.comp PolyTDenseReadout.ownedSuffix_numbered
    (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp cap_numbered (NumberedPolyTWitness.id'.fst.fst : NumberedPolyTWitness (fun p : ColorInput × TableData => p.1.1)))
      (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd (NumberedPolyTWitness.const (⟨0,0⟩ : GIR.Complexity.SignedTotals))))
  let hv : NumberedPolyTWitness (fun s : GIR.Complexity.SignedTotals => s.value) := by
    apply NumberedPolyTWitness.of_wd (show NumberedPolyTWitness (fun p : Nat × Nat => (p.1 : Int) - (p.2 : Int)) by numbered_fun)
      (fun s : GIR.Complexity.SignedTotals => (s.positive,s.negative))
    · intro s; rfl
    · intro s; rfl
  exact NumberedPolyTWitness.comp hv h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def cluster_numbered (hA : NumberedPolyTWitness (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) :
    NumberedStepped cluster := by
  unfold cluster
  exact NumberedStepped.foldWhile (NumberedStepped.ofFun assignmentPayload_numbered)
    assignmentStart_numbered assignmentNext_numbered (assignmentAdvance_numbered hA) (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def alloc_numbered : NumberedStepped alloc where
  enc := inferInstanceAs (Enc AllocationState)
  carried := inferInstanceAs (Carried AllocationState)
  init := inl' (prodMk cap_numbered (prodMk axis_numbered
    (prodMk (add cap_numbered (const 1)) (const []))))
  step := (sumCore weightStep_numbered fillStep_numbered).congr (fun s => by
    rcases s with ⟨c,n,k,ws⟩ | ⟨n,ws,z⟩ <;> rfl)
  out := by
    let h : NumberedPolyTWitness (fun p : FillState => if p.1=0 then some p.2 else none) := by numbered_fun
    exact (sumCore (const (none : Option Buffers) : NumberedPolyTWitness (fun _ : WeightState => none)) h).congr
      (fun s => by cases s <;> rfl)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def colorTable_numbered (hA : NumberedPolyTWitness (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) :
    NumberedStepped colorTable := by
  unfold colorTable
  exact NumberedStepped.foldWhile (cluster_numbered hA)
    colorStart_numbered colorNext_numbered colorAdvance_numbered colorInitial_numbered

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def bind_numbered {α β γ : Type} [Enc α] [Enc β] [Enc γ] [HasSize α] [Carried α]
    (M : Stepped α β) (N : Stepped (α × β) γ)
    (m : NumberedStepped M) (n : NumberedStepped N) : NumberedStepped (bind M N) := by
  letI : Enc M.σ := m.enc
  letI : Carried M.σ := m.carried
  letI : Enc N.σ := n.enc
  letI : Carried N.σ := n.carried
  refine { enc := inferInstanceAs (Enc ((α × M.σ) ⊕ N.σ)), carried := inferInstanceAs (Carried ((α × M.σ) ⊕ N.σ)), init := inl' (prodMk id' m.init), step := ?_, out := ?_ }
  · let hno : NumberedPolyTWitness (fun p : α × M.σ => (Sum.inl (p.1,M.step p.2) : (α × M.σ) ⊕ N.σ)) :=
      inl' (prodMk id'.fst (comp m.step id'.snd))
    let hyes : NumberedPolyTWitness (fun p : (α × M.σ) × β => (Sum.inr (N.init (p.1.1,p.2)) : (α × M.σ) ⊕ N.σ)) :=
      inr' (comp n.init (prodMk id'.fst.fst id'.snd))
    let hleft := optionElim (f:=fun (p : α × M.σ) b => (Sum.inr (N.init (p.1,b)) : (α × M.σ) ⊕ N.σ))
      (comp m.out id'.snd) hno hyes
    exact (sumCore hleft (inr' n.step)).congr (fun s => by
      rcases s with p | q
      · simp only [Sum.elim_inl, Stepped.bind]
        cases M.out p.2 <;> rfl
      · rfl)
  · exact (sumCore (const (none : Option γ) : NumberedPolyTWitness (fun _ : α × M.σ => none)) n.out).congr
      (fun s => by cases s <;> rfl)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def contraction_numbered (hA : NumberedPolyTWitness (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) :
    NumberedStepped machine :=
  bind_numbered alloc afterAlloc alloc_numbered
    (bind_numbered colorTable (ofFun readout) (colorTable_numbered hA) (NumberedStepped.ofFun readout_numbered))


end GIR.Complexity.PolyTContractionRun
