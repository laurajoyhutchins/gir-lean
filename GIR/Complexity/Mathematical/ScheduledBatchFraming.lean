import GIR.Complexity.Mathematical.UniformResourceEnvelope
import GIR.Complexity.Mathematical.BatchAppendArithmetic
import GIR.Complexity.Machine.ProducerBatchAppend

/-! Charge the actual append command for each scheduled contraction
batch, including the final measured order restoration. Serialized term
lists and axis words remain explicit input boundaries of each append;
this module neither generates them nor claims a linked producer trace. -/
namespace GIR.Complexity.Mathematical.ScheduledBatchFraming
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open GIR.SAT.Sparsification
open GIR.SAT.Sparsification.Traversal GIR.SAT.Sparsification.Totality
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open SparseCountProgram Section46 PreparedBatchProduction
open DisjointBranch ScheduledBatchVolume BatchVolumeArithmetic
open ScheduledBatchMass ProgramEncoding
open ContractionBatch (Batch)
open UniformResourceEnvelope

/-- Exact Eval count from ProducerBatchAppend.command_eval. -/
def appendSteps (b : Batch) : Nat :=
  5*b.axisWord.length+8+(3*b.payload.length+3+(5*b.payload.length+7))

def appendCharge (bs : List Batch) : Nat := (bs.map appendSteps).sum

/-- Includes the measured restoration allowance from
ProducerFrameMachine.restoreBatchOrder_eval, but not the handoff
between commands or the creation of their preloaded operands. -/
theorem append_and_restore_le (bs : List Batch) (steps : Nat)
    (hsteps : steps ≤ 10*(encodeRecords (bs.map Batch.payload)).length) :
    appendCharge bs + steps ≤ 20*(encodeRecords (bs.map Batch.payload)).length := by
  have ha := BatchAppendArithmetic.append_sum_le bs
    (fun b => b.payload.length) appendSteps
    (fun b _ => ProducerBatchAppend.command_allowance b)
  change appendCharge bs ≤ 20*((bs.map (fun b => b.payload.length)).sum+bs.length) at ha
  have he := encodeRecords_length (bs.map Batch.payload)
  simp only [List.map_map,List.length_map,Function.comp_def] at he
  have hr : steps ≤ 10*(1+2*(bs.map (fun b => b.payload.length)).sum+2*bs.length) := by
    omega
  have h := BatchAppendArithmetic.append_reverse_le
    (appendCharge bs) ((bs.map (fun b => b.payload.length)).sum) bs.length steps ha hr
  omega

/-- Concrete charge on the actual scheduled batches. The existing
preloaded consumer allowance already includes the entire stream volume. -/
theorem scheduled_append_and_restore_le (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (steps : Nat)
    (hsteps : steps ≤ 10*(encodeRecords ((scheduledBatches 1 r r N f).map Batch.payload)).length) :
    appendCharge (scheduledBatches 1 r r N f) + steps ≤
      20*UniformCount.consumerAllowance r N f := by
  have h := append_and_restore_le (scheduledBatches 1 r r N f) steps hsteps
  have hs : (encodeRecords ((scheduledBatches 1 r r N f).map Batch.payload)).length ≤
      ScheduledStreamInput.volumeBound 1 r r N f :=
    scheduled_stream_length 1 r r N f (by decide) (by omega) (by omega) hv
  have hc : ScheduledStreamInput.volumeBound 1 r r N f ≤
      UniformCount.consumerAllowance r N f := by
    unfold UniformCount.consumerAllowance ScheduledStreamInput.inputBound
    omega
  exact h.trans (Nat.mul_le_mul_left _ (hs.trans hc))

/-- The existing scheduled resource dimension is contained in the
common terminal envelope, including the one-unit reserve. -/
theorem producerDimension_succ_le (n : Nat)
    (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) :
    let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
    ProducerResources.producerDimension (scheduleRate n) t.n t.formula + 1 ≤
      terminalEnvelope n F := by
  dsimp only
  unfold terminalEnvelope
  dsimp only
  omega

/-- The concrete framing charge is bounded by a fixed multiple of the
same envelope used by the uniform DFS charge theorem. -/
theorem terminal_append_and_restore_le (n : Nat)
    (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n))
    (hw : OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F)
    (ht : SparsePriority.select F (scheduleThreshold n) = none) :
    let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
    let r := scheduleRate n
    let bs := scheduledBatches 1 r r t.n t.formula
    ∀ steps, steps ≤ 10*(encodeRecords (bs.map Batch.payload)).length →
      appendCharge bs + steps ≤ 20*terminalEnvelope n F := by
  dsimp only
  let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
  let r := scheduleRate n
  obtain ⟨C,hC⟩ := UniformCount.terminal_dimensions
  obtain ⟨_,_,hv⟩ := hC n F hw ht
  intro steps hsteps
  have h := scheduled_append_and_restore_le r t.n t.formula
    (scheduleRate_ge n) hv steps hsteps
  have hc : UniformCount.consumerAllowance r t.n t.formula ≤ terminalEnvelope n F := by
    change UniformCount.consumerAllowance r t.n t.formula ≤
      (preparationVisits r t.n t.formula +
        ((scheduledBatchReceipts 1 r r t.n t.formula).map Prod.snd).sum +
        UniformCount.enumerationCharge r t.n t.formula +
        UniformCount.consumerAllowance r t.n t.formula) +
        ProducerResources.producerDimension r t.n t.formula + 1
    omega
  exact h.trans (Nat.mul_le_mul_left _ hc)

#print axioms append_and_restore_le
#print axioms scheduled_append_and_restore_le
#print axioms producerDimension_succ_le
#print axioms terminal_append_and_restore_le
end GIR.Complexity.Mathematical.ScheduledBatchFraming
