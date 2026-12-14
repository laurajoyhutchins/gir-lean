import GIR.Complexity.Composition.NumberedPreparation
import GIR.Complexity.Composition.PolyTScheduledResource

namespace GIR.Complexity.ProducerControl
open Groundwork NumberedPolyTWitness

def maskControlNext_numbered : NumberedPolyTWitness maskControlNext := by
  let h : NumberedPolyTWitness maskNext := by unfold maskNext; dsimp only; numbered_fun
  exact h.congr maskNext_eq

def choiceControlNext_numbered : NumberedPolyTWitness choiceControlNext := by
  let h : NumberedPolyTWitness choiceNext := by unfold choiceNext; dsimp only; numbered_fun
  exact h.congr choiceNext_eq

end GIR.Complexity.ProducerControl

namespace GIR.Complexity.PolyTContextLoop
open Groundwork NumberedPolyTWitness
variable {α β τ : Type} [Enc α] [Enc β] [Enc τ]

def guard_numbered (select : α → Option β) (D : Stepped β Int)
    (w : NumberedStepped D) (hs : NumberedPolyTWitness select) :
    NumberedStepped (guard select D) := by
  letI : Enc D.σ := w.enc
  letI : Carried D.σ := w.carried
  exact {
    enc := inferInstanceAs (Enc (Option D.σ))
    carried := inferInstanceAs (Carried (Option D.σ))
    init := by
      change NumberedPolyTWitness (fun a : α => (select a).map D.init)
      exact optionMap (f := fun (_ : α) b => D.init b)
        (comp w.init (snd id')) hs
    step := by
      change NumberedPolyTWitness (fun s : Option D.σ => s.map D.step)
      exact optionMap (f := fun (_ : Option D.σ) s => D.step s)
        (comp w.step (snd id')) id'
    out := by
      change NumberedPolyTWitness (fun s : Option D.σ => s.elim (some (0 : Int)) D.out)
      exact optionElim (f := fun (_ : Option D.σ) s => D.out s)
        id' (const (some (0 : Int))) (comp w.out (snd id')) }

def machine_numbered [HasSize α] [HasSize τ] [Carried α] [Carried τ]
    (start : α → Option τ) (next : α → τ → Option τ) (select : α → τ → Option β)
    (D : Stepped β Int) (w : NumberedStepped D)
    (hs : NumberedPolyTWitness start)
    (hn : NumberedPolyTWitness (fun p : α × τ => next p.1 p.2))
    (hp : NumberedPolyTWitness (fun p : α × τ => select p.1 p.2)) :
    NumberedStepped (machine start next select D) := by
  let g := guard_numbered (fun p : α × τ => select p.1 p.2) D w hp
  let hstart : NumberedPolyTWitness (startWith start) :=
    optionMap (f := fun (a : α) c => (a,c)) (prodMk (fst id') (snd id')) hs
  let hnext : NumberedPolyTWitness (nextWith next) :=
    optionMap (f := fun (p : α × τ) c => (p.1,c))
      (prodMk (fst (fst id')) (snd id')) hn
  let hadd : NumberedPolyTWitness (fun p : Int × (α × τ) × Int => p.1+p.2.2) :=
    addZ (fst id') (snd (snd id'))
  exact NumberedStepped.foldWhile g hstart hnext hadd (const (0 : Int))

end GIR.Complexity.PolyTContextLoop

namespace GIR.Complexity.PolyTDenseTraversal
open Groundwork PolyTTraversal ProducerControl GIR.RobustRetrieval NumberedPolyTWitness

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def maskStart_numbered : NumberedPolyTWitness (fun p : Nat × Nat => maskStart p.1 p.2) := by
  unfold maskStart; numbered_fun

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def choiceStart_numbered : NumberedPolyTWitness choiceStart := by
  unfold choiceStart; numbered_fun

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def maskNextOption_numbered : NumberedPolyTWitness maskNextOption := by
  unfold maskNextOption cursorStart maskControlLive
  exact comp (f := fun c : MaskControl => if c.2.2.2.2 then some c else none)
    (by numbered_fun) maskControlNext_numbered

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def choiceNextOption_numbered : NumberedPolyTWitness choiceNextOption := by
  unfold choiceNextOption cursorStart choiceControlLive
  exact comp (f := fun c : ChoiceControl => if c.2.2.2.2 then some c else none)
    (by numbered_fun) choiceControlNext_numbered

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def maskPayload_numbered : NumberedPolyTWitness maskPayload := by
  unfold maskPayload; numbered_fun

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def choicePayload_numbered : NumberedPolyTWitness choicePayload := by
  unfold choicePayload; numbered_fun

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def axisStart_numbered : NumberedPolyTWitness axisStart := by
  unfold axisStart; numbered_fun

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def axisNext_numbered : NumberedPolyTWitness (fun p : Nat × Nat => axisNext p.1 p.2) := by
  unfold axisNext; numbered_fun

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def masks_numbered {α β : Type} [Enc α] [Enc β] [HasSize α] [Carried α]
    (n cap : α → Nat) (build : α → Mask → β) (D : Stepped β Int) (w : NumberedStepped D)
    (hn : NumberedPolyTWitness n) (hc : NumberedPolyTWitness cap)
    (hb : NumberedPolyTWitness (fun p : α × Mask => build p.1 p.2)) :
    NumberedStepped (masks n cap build D) := by
  apply PolyTContextLoop.machine_numbered _ _ _ D w
  · exact comp (g := fun a : α => (n a,cap a)) maskStart_numbered (prodMk hn hc)
  · exact comp maskNextOption_numbered (snd id')
  · exact optionMap (f := fun (p : α × MaskControl) m => build p.1 m)
      (comp hb (prodMk (fst (fst id')) (snd id')))
      (comp maskPayload_numbered (snd id'))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def advice_numbered {α β : Type} [Enc α] [Enc β] [HasSize α] [Carried α]
    (rad : α → List Nat) (build : α → List Nat → β) (D : Stepped β Int) (w : NumberedStepped D)
    (hr : NumberedPolyTWitness rad)
    (hb : NumberedPolyTWitness (fun p : α × List Nat => build p.1 p.2)) :
    NumberedStepped (advice rad build D) := by
  apply PolyTContextLoop.machine_numbered _ _ _ D w
  · exact comp choiceStart_numbered hr
  · exact comp choiceNextOption_numbered (snd id')
  · exact optionMap (f := fun (p : α × ChoiceControl) d => build p.1 d)
      (comp hb (prodMk (fst (fst id')) (snd id')))
      (comp choicePayload_numbered (snd id'))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def axes_numbered {α β : Type} [Enc α] [Enc β] [HasSize α] [Carried α]
    (w : α → Nat) (build : α → Nat → β) (D : Stepped β Int) (d : NumberedStepped D)
    (hw : NumberedPolyTWitness w)
    (hb : NumberedPolyTWitness (fun p : α × Nat => build p.1 p.2)) :
    NumberedStepped (axes w build D) := by
  apply PolyTContextLoop.machine_numbered _ _ _ D d
  · exact comp axisStart_numbered hw
  · exact comp axisNext_numbered (prodMk (comp hw (fst id')) (snd id'))
  · exact some' hb

open PolyTOccupiedCopies

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def radices_numbered : NumberedPolyTWitness radices := by
  unfold radices
  let hm : NumberedPolyTWitness (fun p : PreparedOutput × List SlotData =>
      p.1.1.2.1.map fun _ => p.2.length+1) :=
    map (f := fun (p : PreparedOutput × List SlotData) (_ : Mask) => p.2.length+1)
      (add (length (snd (fst id'))) (const 1)) (fst (snd (fst (fst id'))))
  exact flatMap (f := fun (p : PreparedOutput) (b : List SlotData) =>
    p.1.2.1.map fun _ => b.length+1) hm (fst (snd (snd (fst id'))))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def width_numbered : NumberedPolyTWitness width := by unfold width; numbered_fun
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def incidences_numbered : NumberedPolyTWitness incidences := by unfold incidences; numbered_fun

/-- The four nested loops are assembled in their original source order. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def body_numbered (D : Contraction) (w : NumberedStepped D) : NumberedStepped (body D) := by
  let hm : NumberedStepped (maskBody D) := masks_numbered _ _ _ D w
    (comp incidences_numbered (fst (fst (fst id')))) (by numbered_fun) id'
  let hg : NumberedStepped (gammaBody D) := advice_numbered _ _ (maskBody D) hm
    (comp radices_numbered (fst (fst id'))) id'
  let ha : NumberedStepped (axisBody D) := axes_numbered _ _ (gammaBody D) hg
    (comp width_numbered (fst id')) id'
  let he : NumberedStepped (signedBody D) := advice_numbered _ _ (axisBody D) ha radices_numbered id'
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
    (EncodedSize.witnessSizePolynomial radices_numbered.witness)
    (EncodedSize.witnessSize_monotone radices_numbered.witness)
    (EncodedSize.witnessSize_sound radices_numbered.witness)

#print axioms concreteScheduledDimensionsWitness

end GIR.Complexity.PolyTDenseTraversal

namespace GIR.Complexity.ConstructiveHost
open Groundwork GIR.Contract.V1

def assembleFromContraction (w : NumberedStepped PolyTContractionRun.machine) : Program :=
  assembleFromDense (PolyTDenseTraversal.body_numbered PolyTContractionRun.machine w)

theorem assembleFromContraction_accepts
    (w : NumberedStepped PolyTContractionRun.machine) :
    Accepts (assembleFromContraction w) :=
  assembleFromDense_accepts (PolyTDenseTraversal.body_numbered PolyTContractionRun.machine w)

end GIR.Complexity.ConstructiveHost
