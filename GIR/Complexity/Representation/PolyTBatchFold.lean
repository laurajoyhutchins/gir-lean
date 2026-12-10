import GIR.Complexity.Representation.PolyTBatchConsumer
import GIR.Complexity.Representation.SchemeBatches

/-! Adapt existing GIR batch records to the shared typed consumer.
Do not reimplement the consumer or its resource invariant. -/
namespace GIR.Complexity.PolyTBatchFold
open Groundwork GIR.Algebra PolyTOwnedFold PolyTSignedTotals
open ContractionBatch (Batch)
open OAI.Algorithms.SubexponentialSAT

instance : Enc TermWords where
  toV w := Enc.toV (w.negative, w.magnitude, w.coordinates)

instance : Enc Batch where
  toV b := Enc.toV (b.axis, b.terms)

private theorem binary_value_eq (w : List Bool) :
    PolyT.bval w = BinaryArithmetic.toNat w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [PolyT.bval_cons, BinaryArithmetic.toNat_cons, ih]
    cases b <;> simp <;> omega

/-- Use imported numeric operations on the existing term record. -/
theorem term_poly : PolyT (TermWords.term : TermWords → Exponent × Int) := by
  let f : Bool × List Bool × List (List Bool) → Exponent × Int := fun p =>
    (p.2.2.map PolyT.bval, PolyT.mkZ p.1 (PolyT.bval p.2.1))
  have hm : PolyT (fun p : Bool × List Bool × List (List Bool) =>
      p.2.2.map PolyT.bval) :=
    PolyT.map (f := fun (_ : Bool × List Bool × List (List Bool)) w => PolyT.bval w)
      (by fun_prop) (by fun_prop)
  have hz : PolyT (fun p : Bool × List Bool × List (List Bool) =>
      PolyT.mkZ p.1 (PolyT.bval p.2.1)) := by fun_prop
  have hf : PolyT f := PolyT.prodMk hm hz
  apply PolyT.of_wd hf (fun w : TermWords => (w.negative, w.magnitude, w.coordinates))
  · intro w; rfl
  · intro w
    have hv : PolyT.bval = BinaryArithmetic.toNat := funext binary_value_eq
    have he : f (w.negative, w.magnitude, w.coordinates) = w.term := by
      cases w with
      | mk negative magnitude coordinates =>
        cases negative <;> simp [f, TermWords.term, PolyT.mkZ, hv]
    rw [he]

def decodeBatch (b : Batch) : Nat × Poly :=
  (b.axis, b.terms.map TermWords.term)

theorem decodeBatch_poly : PolyT decodeBatch := by
  let f : Nat × List TermWords → Nat × Poly := fun p => (p.1, p.2.map TermWords.term)
  have hm : PolyT (fun p : Nat × List TermWords => p.2.map TermWords.term) :=
    PolyT.map (f := fun (_ : Nat × List TermWords) w => w.term)
      (PolyT.comp term_poly (by fun_prop)) (by fun_prop)
  have hf : PolyT f := PolyT.prodMk (by fun_prop) hm
  exact PolyT.of_wd hf (fun b : Batch => (b.axis,b.terms)) (fun _ => rfl) (fun _ => rfl)

abbrev BatchInput := Nat × List Batch × SignedTotals

/-- The existing encoded fields are decoded, in order, with the imported
map theorem. The parent consumer is the only accumulation algorithm. -/
def typedInput (p : BatchInput) : PolyTBatchConsumer.Input :=
  (p.1, p.2.1.map decodeBatch, p.2.2)

theorem typedInput_poly : PolyT typedInput := by
  have hm : PolyT (fun p : BatchInput => p.2.1.map decodeBatch) :=
    PolyT.map (f := fun (_ : BatchInput) b => decodeBatch b)
      (PolyT.comp decodeBatch_poly (by fun_prop)) (by fun_prop)
  exact PolyT.prodMk (by fun_prop) (PolyT.prodMk hm (by fun_prop))

theorem consume_records_poly :
    PolyT (fun p : BatchInput =>
      PolyTBatchConsumer.consume p.1 (p.2.1.map decodeBatch) p.2.2) :=
  PolyT.comp PolyTBatchConsumer.consume_poly typedInput_poly

theorem count_records_poly :
    PolyT (fun p : BatchInput =>
      PolyTBatchConsumer.finalize
        (PolyTBatchConsumer.consume p.1 (p.2.1.map decodeBatch) p.2.2)) :=
  PolyT.comp PolyTBatchConsumer.count_poly typedInput_poly

/-- Same complete ordered batch list and ownership sum, by the
parent's already defined semantic theorem. -/
theorem consume_records_value (cap : Nat) (bs : List Batch) (a : SignedTotals) :
    (PolyTBatchConsumer.consume cap (bs.map decodeBatch) a).value =
      a.value + (bs.map (Batch.value cap)).sum := by
  rw [PolyTBatchConsumer.consume_value, List.map_map]
  rfl

theorem consume_scheme (s : GIR.Scheme.Scheme I H) (cap : Nat) :
    (PolyTBatchConsumer.consume cap ((SchemeBatches.batches s cap).map decodeBatch)
      ⟨0,0⟩).value = GIR.Counting.countWithScheme s cap := by
  rw [consume_records_value, SchemeBatches.batches_value]
  simp [SignedTotals.value]

/-- The actual generated batch's typed view is just its contraction
polynomial, so the producer can emit the typed pair directly without
performing the legacy binary-field serialization and decoding. -/
theorem decode_makeBatch (s : GIR.Scheme.Scheme I H) (eta gamma : H)
    (axis : Nat) (mask : GIR.RobustRetrieval.Mask) :
    decodeBatch (SchemeBatches.makeBatch s eta gamma axis mask) =
      (axis, SchemeBatches.contractPoly s eta gamma axis mask) := by
  change (axis, ((SchemeBatches.makeBatch s eta gamma axis mask).terms.map TermWords.term)) = _
  rw [SchemeBatches.makeBatch_terms]

#print axioms term_poly
#print axioms decodeBatch_poly
#print axioms typedInput_poly
#print axioms consume_records_poly
#print axioms count_records_poly
#print axioms consume_records_value
#print axioms consume_scheme
#print axioms decode_makeBatch
end GIR.Complexity.PolyTBatchFold
