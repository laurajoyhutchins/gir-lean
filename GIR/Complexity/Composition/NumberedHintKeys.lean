import GIR.Complexity.Geography.PolyTHintKeys
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Composition.NumberedSlotAllocation

/-! Data-valued ports of the existing certified operations. Original algorithm and resource proofs are retained. -/
namespace GIR.Complexity.PolyTHintKeys
open Groundwork GIR.RobustRetrieval
open PolyTScheduledWidth
open PolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def extend_numbered : PolyTWitness extend := by
  unfold extend
  numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def weight_numbered : PolyTWitness weight := by
  exact (PolyTWitness.countP (f := fun (_ : Mask) b => b) (by numbered_fun) PolyTWitness.id').congr
    (fun s => (weight_eq_count s).symm)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def selectKeys_numbered : PolyTWitness selectKeys := by
  unfold selectKeys
  exact PolyTWitness.filter (f := fun (p : Nat × List Mask) s => decide (weight s ≤ p.1))
    (PolyTWitness.decide_le (PolyTWitness.comp weight_numbered PolyTWitness.id'.snd) (by numbered_fun)) PolyTWitness.id'.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def step_numbered : PolyTWitness step := by
  unfold step
  exact PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.comp extend_numbered PolyTWitness.id'.snd.snd))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def out_numbered : PolyTWitness out := by
  unfold out
  exact PolyTWitness.cond' (PolyTWitness.isEmpty (PolyTWitness.id'.snd.fst : PolyTWitness (fun s : State => s.2.1)))
    (PolyTWitness.some' (PolyTWitness.comp (g := fun s : State => (s.1,s.2.2)) selectKeys_numbered (by numbered_fun))) (PolyTWitness.const none)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def machine_numbered : IsPolyTWitness machine where
  enc := inferInstanceAs (Enc State)
  carried := inferInstanceAs (Carried State)
  init := prodMk (snd id') (prodMk (fst id') (const [[]]))
  step := step_numbered
  out := out_numbered

end GIR.Complexity.PolyTHintKeys
