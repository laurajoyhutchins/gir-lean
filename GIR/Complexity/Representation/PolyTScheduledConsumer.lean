import GIR.Complexity.Representation.PolyTBatchConsumer
import GIR.Complexity.Representation.ScheduledBatchVolume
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

/-! Transfer the already proved batch volume bound to the compiler's
typed encoding. Legacy framing occurs only in the comparison theorem;
the new executable neither constructs nor decodes those words. -/

open Groundwork ProgramEncoding

private theorem binary_value_eq (w : List Bool) :
    PolyT.bval w = BinaryArithmetic.toNat w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [PolyT.bval_cons, BinaryArithmetic.toNat_cons, ih]
    cases b <;> simp <;> omega

private theorem binary_size_le (w : List Bool) :
    Nat.size (BinaryArithmetic.toNat w) ≤ w.length := by
  rw [Nat.size_le, ← binary_value_eq]
  exact PolyT.bval_lt w

/-- One comparison lemma for all three record-list levels. -/
private theorem len_record_map {α β : Type} [Enc β]
    (xs : List α) (f : α → β) (payload : α → List Bool)
    (h : ∀ x, len (f x) ≤ 4*(payload x).length+2) :
    len (xs.map f) ≤ 4*(encodeRecords (xs.map payload)).length := by
  induction xs with
  | nil => simp [len_nil, encodeRecords_length]
  | cons x xs ih =>
    rw [List.map_cons, len_cons]
    have hx := h x
    simp only [encodeRecords_length, List.map_cons, List.map_map,
      Function.comp_def, List.sum_cons, List.length_cons, List.length_map] at ih ⊢
    omega

private theorem typedTerm_len (w : TermWords) :
    len w.term ≤ 4*w.payload.length+2 := by
  have hc := len_record_map w.coordinates BinaryArithmetic.toNat id (by
    intro bits
    rw [len_nat]
    have h := binary_size_le bits
    omega)
  simp only [List.map_id] at hc
  have ha : w.term.2.natAbs = BinaryArithmetic.toNat w.magnitude := by
    cases w with
    | mk neg mag coords => cases neg <;> simp [TermWords.term]
  have hm := binary_size_le w.magnitude
  rw [← Prod.eta w.term, len_pair, len_int, ha]
  change len (w.coordinates.map BinaryArithmetic.toNat) +
    (3*Nat.size (BinaryArithmetic.toNat w.magnitude)+5)+2 ≤ _
  rw [encodeRecords_length] at hc
  rw [TermWords.payload_length]
  omega

theorem typedBatch_len (b : ContractionBatch.Batch) :
    len (typedBatch b) ≤ 4*b.payload.length+2 := by
  have hp := len_record_map b.terms TermWords.term TermWords.payload typedTerm_len
  have ha : Nat.size b.axis ≤ b.axis+1 := by
    rw [Nat.size_le]
    generalize b.axis = a
    induction a with
    | zero => decide
    | succ a ih => rw [Nat.pow_succ]; omega
  unfold typedBatch ContractionBatch.Batch.payload ContractionBatch.Batch.axisWord
  rw [len_pair, len_nat, List.length_append, Encoding.length_frame, List.length_replicate]
  omega

theorem typedBatches_len (s : Scheme I H) (cap : Nat) :
    len (typedBatches s cap) ≤
      4*(encodeRecords ((SchemeBatches.batches s cap).map ContractionBatch.Batch.payload)).length := by
  rw [typedBatches_eq]
  exact len_record_map _ typedBatch ContractionBatch.Batch.payload typedBatch_len

/-- The typed consumer input is controlled by the very same scheduled
support, coordinate width, coefficient width and batch count bounds.
The bound does not assume that the producer has already been certified. -/
theorem scheduledInput_len (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    len (scheduledInput a b g n f) ≤
      4*(upperExponent (scheduledCap a b g n)+1+
        BatchVolumeArithmetic.streamBits
          (preparedView (scheduledPrepared a b g n f)).width
          (ScheduledBatchVolume.coordinateWidth a b g n f)
          (scheduledBucketExponent a b g n f+1)
          (ScheduledBatchVolume.supportBound a b g n f)
          (ScheduledBatchVolume.batchCount a b g n f))+12 := by
  have hs := ScheduledBatchVolume.scheduled_stream_length a b g n f ha hab hg hv
  have ht := typedBatches_len (preparedView (scheduledPrepared a b g n f))
    (scheduledCap a b g n)
  change len (typedBatches (preparedView (scheduledPrepared a b g n f)) (scheduledCap a b g n)) ≤
    4*(encodeRecords ((scheduledBatches a b g n f).map ContractionBatch.Batch.payload)).length at ht
  have hc := binary_size_le (binaryNat (scheduledCap a b g n))
  rw [BatchRecordModel.binaryNat_toNat] at hc
  have hw := binaryNat_length_le (le_two_pow_upperExponent (scheduledCap a b g n))
  have hz : len (⟨0,0⟩ : SignedTotals) = 6 := by decide
  unfold scheduledInput
  rw [len_pair, len_pair, len_nat, hz]
  omega

#print axioms typedBatch_len
#print axioms typedBatches_len
#print axioms scheduledInput_len

#print axioms typed_makeBatch
#print axioms consume_batches_value
#print axioms scheduled_consume_value
#print axioms scheduled_consume_exact
end GIR.Complexity.PolyTScheduledConsumer
