import GIR.Complexity.Geography.PolyTHintKeys
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedSlotAllocation

/-! Data-valued ports of the existing certified operations. Original algorithm and resource proofs are retained. -/
namespace GIR.Complexity.PolyTHintKeys
open Groundwork GIR.RobustRetrieval
open PolyTScheduledWidth
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def extend_numbered : NumberedPolyTWitness extend := by
  unfold extend
  numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def weight_numbered : NumberedPolyTWitness weight := by
  exact (NumberedPolyTWitness.countP (f := fun (_ : Mask) b => b) (by numbered_fun) NumberedPolyTWitness.id').congr
    (fun s => (weight_eq_count s).symm)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def selectKeys_numbered : NumberedPolyTWitness selectKeys := by
  unfold selectKeys
  exact NumberedPolyTWitness.filter (f := fun (p : Nat × List Mask) s => decide (weight s ≤ p.1))
    (NumberedPolyTWitness.decide_le (NumberedPolyTWitness.comp weight_numbered NumberedPolyTWitness.id'.snd) (by numbered_fun)) NumberedPolyTWitness.id'.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def step_numbered : NumberedPolyTWitness step := by
  unfold step
  exact NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.comp extend_numbered NumberedPolyTWitness.id'.snd.snd))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def out_numbered : NumberedPolyTWitness out := by
  unfold out
  exact NumberedPolyTWitness.cond' (NumberedPolyTWitness.isEmpty (NumberedPolyTWitness.id'.snd.fst : NumberedPolyTWitness (fun s : State => s.2.1)))
    (NumberedPolyTWitness.some' (NumberedPolyTWitness.comp (g := fun s : State => (s.1,s.2.2)) selectKeys_numbered (by numbered_fun))) (NumberedPolyTWitness.const none)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def machine_numbered : NumberedStepped machine where
  enc := inferInstanceAs (Enc State)
  carried := inferInstanceAs (Carried State)
  init := prodMk (snd id') (prodMk (fst id') (const [[]]))
  step := step_numbered
  out := out_numbered

end GIR.Complexity.PolyTHintKeys
