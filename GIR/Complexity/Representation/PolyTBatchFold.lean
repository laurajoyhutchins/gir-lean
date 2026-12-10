import GIR.Complexity.Representation.PolyTOwnedFold
import GIR.Complexity.Representation.SchemeBatches

/-! The existing typed contraction batches, consumed using PolyT's
bounded list fold. Producing them from raw CNF is a separate obligation. -/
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

/-- Each term contributes its encoded length, including signed cancellation.
No bound on the numeric magnitude is required to apply the fold theorem. -/
theorem ownedScanFold_len (cap axis : Nat) (p : Poly) (a : SignedTotals) :
    len (ownedScanFold cap axis p a) ≤ len a + 2*len p := by
  induction p generalizing a with
  | nil => simp [ownedScanFold]
  | cons t ts ih =>
    change len (ownedScanFold cap axis ts
      (if ownerScan cap axis t.1 then a.addInt t.2 else a)) ≤ _
    rw [len_cons]
    have ht : len t = len t.1 + len t.2 + 2 := len_pair _ _
    cases h : ownerScan cap axis t.1
    · simp only [h, Bool.false_eq_true, ite_false]
      have hi := ih a
      omega
    · simp only [h, ite_true]
      have hi := ih (a.addInt t.2)
      have hs := addInt_len a t.2
      omega

def batchStep (cap : Nat) (a : SignedTotals) (b : Batch) : SignedTotals :=
  ownedScanFold cap b.axis (b.terms.map TermWords.term) a

def batchFold (cap : Nat) (bs : List Batch) (a : SignedTotals) : SignedTotals :=
  bs.foldl (batchStep cap) a

abbrev BatchInput := Nat × List Batch × SignedTotals

theorem batchStep_poly :
    PolyT (fun p : BatchInput × SignedTotals × Batch =>
      batchStep p.1.1 p.2.1 p.2.2) := by
  have hd : PolyT (fun p : BatchInput × SignedTotals × Batch => decodeBatch p.2.2) :=
    PolyT.comp decodeBatch_poly (by fun_prop)
  have hf : PolyT (fun p : BatchInput × SignedTotals × Batch =>
      (p.1.1, (decodeBatch p.2.2).1, (decodeBatch p.2.2).2, p.2.1)) :=
    PolyT.prodMk (by fun_prop)
      (PolyT.prodMk hd.fst (PolyT.prodMk hd.snd (by fun_prop)))
  exact (PolyT.comp ownedScanFold_poly hf).congr (fun _ => rfl)

theorem batchFold_poly :
    PolyT (fun p : BatchInput => batchFold p.1 p.2.1 p.2.2) := by
  obtain ⟨t, ht, hm, hb⟩ := PolyT.len_bound decodeBatch_poly
  unfold batchFold
  refine PolyT.foldl_add (g := fun (p : BatchInput) a b => batchStep p.1 a b)
    (by fun_prop) (by fun_prop) batchStep_poly
    ⟨fun n => 2*t n, (PB.const 2).mul ht, ?_⟩
  intro p a b h
  have hmem := len_le_of_mem h
  have htail : len p.2.1 ≤ len p.2 := by rw [len_pair]; omega
  have hinput : len p.2 ≤ len p := by rw [len_pair]; omega
  have hdec := (hb b).trans (hm (hmem.trans (htail.trans hinput)))
  rw [decodeBatch, len_pair] at hdec
  exact (ownedScanFold_len p.1 b.axis (b.terms.map TermWords.term) a).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (by omega)) _)

/-- Exact old batch semantics, retaining every ordered batch and term. -/
theorem batchFold_value (cap : Nat) (bs : List Batch) (a : SignedTotals) :
    (batchFold cap bs a).value = a.value + (bs.map (Batch.value cap)).sum := by
  induction bs generalizing a with
  | nil => simp [batchFold]
  | cons b bs ih =>
    change (batchFold cap bs (batchStep cap a b)).value = _
    rw [ih, batchStep, ownedScanFold_value]
    simp only [Batch.value, List.map_cons, List.sum_cons]
    omega

theorem batchFold_scheme (s : GIR.Scheme.Scheme I H) (cap : Nat) :
    (batchFold cap (SchemeBatches.batches s cap) ⟨0,0⟩).value =
      GIR.Counting.countWithScheme s cap := by
  rw [batchFold_value, SchemeBatches.batches_value]
  simp [SignedTotals.value]

#print axioms term_poly
#print axioms decodeBatch_poly
#print axioms ownedScanFold_len
#print axioms batchStep_poly
#print axioms batchFold_poly
#print axioms batchFold_value
#print axioms batchFold_scheme
end GIR.Complexity.PolyTBatchFold
