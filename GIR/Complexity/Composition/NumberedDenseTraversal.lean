import GIR.Complexity.Composition.NumberedPreparation
import GIR.Complexity.Composition.PolyTScheduledResource

namespace GIR.Complexity.ProducerControl
open Groundwork PolyTWitness

def maskControlNext_numbered : PolyTWitness maskControlNext := by
  let h : PolyTWitness maskNext := by unfold maskNext; dsimp only; numbered_fun
  exact h.congr maskNext_eq

def choiceControlNext_numbered : PolyTWitness choiceControlNext := by
  let h : PolyTWitness choiceNext := by unfold choiceNext; dsimp only; numbered_fun
  exact h.congr choiceNext_eq

end GIR.Complexity.ProducerControl

namespace GIR.Complexity.PolyTContextLoop
open Groundwork PolyTWitness
variable {α β τ : Type} [Enc α] [Enc β] [Enc τ]

@[instance_reducible] def guard_numbered (select : α → Option β) (D : Stepped β Int)
    (w : IsPolyTWitness D) (hs : PolyTWitness select) :
    IsPolyTWitness (guard select D) := by
  letI : Enc D.σ := w.enc
  letI : Carried D.σ := w.carried
  exact {
    enc := inferInstanceAs (Enc (Option D.σ))
    carried := inferInstanceAs (Carried (Option D.σ))
    init := by
      change PolyTWitness (fun a : α => (select a).map D.init)
      exact optionMap (f := fun (_ : α) b => D.init b)
        (comp w.init (snd id')) hs
    step := by
      change PolyTWitness (fun s : Option D.σ => s.map D.step)
      exact optionMap (f := fun (_ : Option D.σ) s => D.step s)
        (comp w.step (snd id')) id'
    out := by
      change PolyTWitness (fun s : Option D.σ => s.elim (some (0 : Int)) D.out)
      exact optionElim (f := fun (_ : Option D.σ) s => D.out s)
        id' (const (some (0 : Int))) (comp w.out (snd id')) }

@[instance_reducible] def machine_numbered [HasSize α] [HasSize τ] [Carried α] [Carried τ]
    (start : α → Option τ) (next : α → τ → Option τ) (select : α → τ → Option β)
    (D : Stepped β Int) (w : IsPolyTWitness D)
    (hs : PolyTWitness start)
    (hn : PolyTWitness (fun p : α × τ => next p.1 p.2))
    (hp : PolyTWitness (fun p : α × τ => select p.1 p.2)) :
    IsPolyTWitness (machine start next select D) := by
  let g := guard_numbered (fun p : α × τ => select p.1 p.2) D w hp
  let hstart : PolyTWitness (startWith start) :=
    optionMap (f := fun (a : α) c => (a,c)) (prodMk (fst id') (snd id')) hs
  let hnext : PolyTWitness (nextWith next) :=
    optionMap (f := fun (p : α × τ) c => (p.1,c))
      (prodMk (fst (fst id')) (snd id')) hn
  let hadd : PolyTWitness (fun p : Int × (α × τ) × Int => p.1+p.2.2) :=
    addZ (fst id') (snd (snd id'))
  exact IsPolyTWitness.foldWhile g hstart hnext hadd (const (0 : Int))

end GIR.Complexity.PolyTContextLoop

namespace GIR.Complexity.PolyTDenseTraversal
open Groundwork PolyTTraversal ProducerControl GIR.RobustRetrieval PolyTWitness

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def maskStart_numbered : PolyTWitness (fun p : Nat × Nat => maskStart p.1 p.2) := by
  unfold maskStart; numbered_fun

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def choiceStart_numbered : PolyTWitness choiceStart := by
  unfold choiceStart; numbered_fun

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def maskNextOption_numbered : PolyTWitness maskNextOption := by
  unfold maskNextOption cursorStart maskControlLive
  exact comp (f := fun c : MaskControl => if c.2.2.2.2 then some c else none)
    (by numbered_fun) maskControlNext_numbered

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def choiceNextOption_numbered : PolyTWitness choiceNextOption := by
  unfold choiceNextOption cursorStart choiceControlLive
  exact comp (f := fun c : ChoiceControl => if c.2.2.2.2 then some c else none)
    (by numbered_fun) choiceControlNext_numbered

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def maskPayload_numbered : PolyTWitness maskPayload := by
  unfold maskPayload; numbered_fun

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def choicePayload_numbered : PolyTWitness choicePayload := by
  unfold choicePayload; numbered_fun

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def axisStart_numbered : PolyTWitness axisStart := by
  unfold axisStart; numbered_fun

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def axisNext_numbered : PolyTWitness (fun p : Nat × Nat => axisNext p.1 p.2) := by
  unfold axisNext; numbered_fun

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def masks_numbered {α β : Type} [Enc α] [Enc β] [HasSize α] [Carried α]
    (n cap : α → Nat) (build : α → Mask → β) (D : Stepped β Int) (w : IsPolyTWitness D)
    (hn : PolyTWitness n) (hc : PolyTWitness cap)
    (hb : PolyTWitness (fun p : α × Mask => build p.1 p.2)) :
    IsPolyTWitness (masks n cap build D) := by
  apply PolyTContextLoop.machine_numbered _ _ _ D w
  · exact comp (g := fun a : α => (n a,cap a)) maskStart_numbered (prodMk hn hc)
  · exact comp maskNextOption_numbered (snd id')
  · exact optionMap (f := fun (p : α × MaskControl) m => build p.1 m)
      (comp hb (prodMk (fst (fst id')) (snd id')))
      (comp maskPayload_numbered (snd id'))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def advice_numbered {α β : Type} [Enc α] [Enc β] [HasSize α] [Carried α]
    (rad : α → List Nat) (build : α → List Nat → β) (D : Stepped β Int) (w : IsPolyTWitness D)
    (hr : PolyTWitness rad)
    (hb : PolyTWitness (fun p : α × List Nat => build p.1 p.2)) :
    IsPolyTWitness (advice rad build D) := by
  apply PolyTContextLoop.machine_numbered _ _ _ D w
  · exact comp choiceStart_numbered hr
  · exact comp choiceNextOption_numbered (snd id')
  · exact optionMap (f := fun (p : α × ChoiceControl) d => build p.1 d)
      (comp hb (prodMk (fst (fst id')) (snd id')))
      (comp choicePayload_numbered (snd id'))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def axes_numbered {α β : Type} [Enc α] [Enc β] [HasSize α] [Carried α]
    (w : α → Nat) (build : α → Nat → β) (D : Stepped β Int) (d : IsPolyTWitness D)
    (hw : PolyTWitness w)
    (hb : PolyTWitness (fun p : α × Nat => build p.1 p.2)) :
    IsPolyTWitness (axes w build D) := by
  apply PolyTContextLoop.machine_numbered _ _ _ D d
  · exact comp axisStart_numbered hw
  · exact comp axisNext_numbered (prodMk (comp hw (fst id')) (snd id'))
  · exact some' hb

open PolyTOccupiedCopies

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def radices_numbered : PolyTWitness radices := by
  unfold radices
  let hm : PolyTWitness (fun p : PreparedOutput × List SlotData =>
      p.1.1.2.1.map fun _ => p.2.length+1) :=
    map (f := fun (p : PreparedOutput × List SlotData) (_ : Mask) => p.2.length+1)
      (add (length (snd (fst id'))) (const 1)) (fst (snd (fst (fst id'))))
  exact flatMap (f := fun (p : PreparedOutput) (b : List SlotData) =>
    p.1.2.1.map fun _ => b.length+1) hm (fst (snd (snd (fst id'))))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def width_numbered : PolyTWitness width := by unfold width; numbered_fun
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def incidences_numbered : PolyTWitness incidences := by unfold incidences; numbered_fun

/-- The four nested loops are assembled in their original source order. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def body_numbered (D : Contraction) (w : IsPolyTWitness D) : IsPolyTWitness (body D) := by
  let hm : IsPolyTWitness (maskBody D) := masks_numbered _ _ _ D w
    (comp incidences_numbered (fst (fst (fst id')))) (by numbered_fun) id'
  let hg : IsPolyTWitness (gammaBody D) := advice_numbered _ _ (maskBody D) hm
    (comp radices_numbered (fst (fst id'))) id'
  let ha : IsPolyTWitness (axisBody D) := axes_numbered _ _ (gammaBody D) hg
    (comp width_numbered (fst id')) id'
  let he : IsPolyTWitness (signedBody D) := advice_numbered _ _ (axisBody D) ha radices_numbered id'
  exact he.mapOut (toNat id')

/-- Scheduled physical dimensions certified by the actual preparation
and radix producers, with no existential polynomial parameters. -/
open GIR.Geography GIR.Counting GIR.RobustRetrieval in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def concreteScheduledDimensionsWitness (C : Nat) :
    UniformResourceWitness (fun bound =>
      ∀ x : PolyTPreparationRun.Input,
        PolyTPreparationRun.reducedVariableCount x ≤
          C * (scheduleScale (PolyTPreparationRun.originalVariableCount x))^4 *
            PolyTPreparationRun.originalVariableCount x →
        validGraph (PolyTPreparationRun.reducedVariableCount x)
          ((PolyTPreparationRun.reducedFormula x).map (List.map Prod.fst)) = true →
        PhysicalDimensions (PolyTPreparationRun.expected x)
          (bound (PolyTPreparationRun.originalVariableCount x) (size x + 2))) :=
  scheduledDimensionsWitness C PolyTPreparationRun.concretePreparationBudgetWitness
    PolyTPreparationRun.concretePreparationBudget_sound
    (EncodedSize.witnessSizePolynomial radices_numbered)
    (EncodedSize.witnessSize_monotone radices_numbered)
    (EncodedSize.witnessSize_sound radices_numbered)

#print axioms concreteScheduledDimensionsWitness

end GIR.Complexity.PolyTDenseTraversal

namespace GIR.Complexity.ConstructiveHost
open Groundwork GIR.Contract.V1

def assembleFromContraction (w : IsPolyTWitness PolyTContractionRun.machine) : Program :=
  assembleFromDense (PolyTDenseTraversal.body_numbered PolyTContractionRun.machine w)

theorem assembleFromContraction_accepts
    (w : IsPolyTWitness PolyTContractionRun.machine) :
    Accepts (assembleFromContraction w) :=
  assembleFromDense_accepts (PolyTDenseTraversal.body_numbered PolyTContractionRun.machine w)

end GIR.Complexity.ConstructiveHost
