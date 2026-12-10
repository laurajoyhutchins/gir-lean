import GIR.Complexity.Representation.PolyTBatchConsumer
import GIR.Complexity.Representation.ScheduledBatchMass
import GIR.Counting.ModelCountEquality

/-! Bind the typed consumer to the real geographic batch collector.
This is a functional boundary theorem, not a certificate of producer
construction cost. The typed input is the same ordered polynomials,
with no precomputed ownership flags. -/
namespace GIR.Complexity.PolyTScheduledConsumer

open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open ScheduledBatchMass PolyTBatchConsumer
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

def typedBatch (b : ContractionBatch.Batch) : PolyTBatchConsumer.Batch :=
  (b.axis, b.terms.map TermWords.term)

theorem typedBatch_value (cap : Nat) (b : ContractionBatch.Batch) :
    (((typedBatch b).2.filter fun t =>
      owner cap t.1 == some (typedBatch b).1).map Prod.snd).sum = b.value cap :=
  rfl

theorem typed_makeBatch (s : Scheme I H) (eta gamma : H) (axis : Nat) (mask : Mask) :
    typedBatch (SchemeBatches.makeBatch s eta gamma axis mask) =
      (axis, SchemeBatches.contractPoly s eta gamma axis mask) := by
  change (axis, ((SchemeBatches.makeBatch s eta gamma axis mask).terms.map TermWords.term)) = _
  rw [SchemeBatches.makeBatch_terms]

/-- Emit the typed polynomial directly. Neither termWords nor binary
decoding is evaluated on the new producer/consumer path. -/
def typedBatches (s : Scheme I H) (cap : Nat) : List PolyTBatchConsumer.Batch :=
  BatchMassEnvelope.collect s cap (fun eta gamma axis mask =>
    (axis, SchemeBatches.contractPoly s eta gamma axis mask))

theorem typedBatches_eq (s : Scheme I H) (cap : Nat) :
    typedBatches s cap = (SchemeBatches.batches s cap).map typedBatch := by
  rw [SchemeBatches.batches_map]
  unfold typedBatches BatchMassEnvelope.collect BatchMassEnvelope.collectRev
  simp only [typed_makeBatch]

def scheduledInput (a b g n : Nat) (f : GIR.CNF.Formula) : PolyTBatchConsumer.Input :=
  (scheduledCap a b g n,
    typedBatches (preparedView (scheduledPrepared a b g n f)) (scheduledCap a b g n), ⟨0,0⟩)

theorem scheduledInput_eq (a b g n : Nat) (f : GIR.CNF.Formula) :
    scheduledInput a b g n f =
      (scheduledCap a b g n, (scheduledBatches a b g n f).map typedBatch, ⟨0,0⟩) := by
  unfold scheduledInput scheduledBatches
  rw [typedBatches_eq]

#print axioms typedBatches_eq
#print axioms scheduledInput_eq

theorem consume_batches_value (cap : Nat) (bs : List ContractionBatch.Batch) (s : SignedTotals) :
    (consume cap (bs.map typedBatch) s).value =
      s.value + (bs.map (ContractionBatch.Batch.value cap)).sum := by
  rw [consume_value, List.map_map]
  rfl

/-- Reuse the existing geographic correctness theorem at the semantic
consumer boundary, rather than importing any physical consumer proof. -/
theorem scheduled_consume_value (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let p := scheduledInput a b g n f
    (consume p.1 p.2.1 p.2.2).value = (GIR.CNF.modelCount n f : Int) := by
  dsimp only
  rw [scheduledInput_eq]
  change (consume (scheduledCap a b g n) ((scheduledBatches a b g n f).map typedBatch)
    ⟨0,0⟩).value = _
  rw [consume_batches_value, scheduled_batches_value, scheduledTotals_value]
  simp only [SignedTotals.value, Int.ofNat_zero, Int.sub_zero, Int.zero_add]
  exact countWithScheme_eq_modelCount _ n _ f (scheduled_scheme_valid a b g n f ha hab hg hv)

theorem scheduled_consume_exact (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let p := scheduledInput a b g n f
    finalize (consume p.1 p.2.1 p.2.2) = GIR.CNF.modelCount n f := by
  let p := scheduledInput a b g n f
  have hv' : (consume p.1 p.2.1 p.2.2).value = (GIR.CNF.modelCount n f : Int) :=
    scheduled_consume_value a b g n f ha hab hg hv
  have hn : 0 ≤ (consume p.1 p.2.1 p.2.2).value := by rw [hv']; omega
  have he := (finalize_exact (consume p.1 p.2.1 p.2.2) hn).trans hv'
  change finalize (consume p.1 p.2.1 p.2.2) = GIR.CNF.modelCount n f
  omega

#print axioms typed_makeBatch
#print axioms consume_batches_value
#print axioms scheduled_consume_value
#print axioms scheduled_consume_exact
end GIR.Complexity.PolyTScheduledConsumer
