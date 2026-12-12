import GIR.Complexity.Representation.PolyTSignedTotals
import GIR.Complexity.Representation.OwnedScanFold
import ToTuring.Lib.List2

/-! Certify the existing ownership-filtered coefficient traversal using
the imported typed computation library. No new machine instructions. -/
namespace GIR.Complexity.PolyTOwnedFold

open Groundwork GIR.Algebra PolyTSignedTotals

private theorem singletonSlice_any (e : List Nat) (axis : Nat) (f : Nat → Bool) :
    ((e.drop axis).take 1).any f = (e[axis]?).any f := by
  induction e generalizing axis with
  | nil => simp
  | cons d ds ih =>
    cases axis with
    | zero => simp
    | succ axis => simpa using ih axis

/-- The same inclusive first-low-coordinate test as the existing scan.
All list traversal and natural comparison primitives come from PolyT. -/
theorem ownerScan_poly :
    PolyT (fun p : Nat × Nat × Exponent => ownerScan p.1 p.2.1 p.2.2) := by
  have h : PolyT (fun p : Nat × Nat × Exponent =>
    !((p.2.2.take p.2.1).any (fun d => decide (d ≤ p.1))) &&
    (((p.2.2.drop p.2.1).take 1).any (fun d => decide (d ≤ p.1)))) := by
    fun_prop
  exact h.congr fun p => by simp only [ownerScan, singletonSlice_any]

private theorem totals_len (a : SignedTotals) :
    len a = len a.positive + len a.negative + 2 := by
  change len (a.positive, a.negative) = _
  exact len_pair _ _

/-- Adding a signed coefficient increases the encoded accumulator length
by at most its encoded length plus a fixed framing allowance. -/
theorem addInt_len (a : SignedTotals) (z : Int) :
    len (a.addInt z) ≤ len a + len z + 4 := by
  have h (v : Nat) : len (v + z.natAbs) ≤ len v + len z.natAbs + 4 :=
    (len_nat_mono (show v + z.natAbs ≤ v + v + z.natAbs by omega)).trans
      (PolyT.len_dbl_add_le v z.natAbs)
  have hz : len z.natAbs ≤ len z := by rw [len_nat, len_int]; omega
  rw [totals_len, totals_len]
  by_cases hn : z < 0
  · simp only [SignedTotals.addInt, SignedTotals.push, hn, decide_true, ite_true]
    have hp := h a.negative
    omega
  · simp only [SignedTotals.addInt, SignedTotals.push, hn, decide_false, Bool.false_eq_true, ite_false]
    have hp := h a.positive
    omega

/-- Reusable length monotonicity for fields of a typed product. -/
theorem encoded_fst_le {α β : Type} [Enc α] [Enc β] (a : α) (b : β) :
    len a ≤ len (a,b) := by
  rw [len_pair]
  omega

theorem encoded_snd_le {α β : Type} [Enc α] [Enc β] (a : α) (b : β) :
    len b ≤ len (a,b) := by
  rw [len_pair]
  omega

abbrev Input := Nat × Nat × Poly × SignedTotals
abbrev Term := Exponent × Int

/-- The actual callback, including the ownership test, is polynomial-time. -/
theorem callback_poly :
    PolyT (fun p : Input × SignedTotals × Term =>
      if ownerScan p.1.1 p.1.2.1 p.2.2.1 then
        p.2.1.addInt p.2.2.2 else p.2.1) := by
  have hc : PolyT (fun p : Input × SignedTotals × Term =>
      ownerScan p.1.1 p.1.2.1 p.2.2.1) :=
    PolyT.comp (g := fun p : Input × SignedTotals × Term =>
      (p.1.1, p.1.2.1, p.2.2.1)) ownerScan_poly (by fun_prop)
  have ha : PolyT (fun p : Input × SignedTotals × Term =>
      p.2.1.addInt p.2.2.2) :=
    PolyT.comp (g := fun p : Input × SignedTotals × Term =>
      (p.2.1, p.2.2.2)) addInt_poly (by fun_prop)
  have hb : PolyT (fun p : Input × SignedTotals × Term => p.2.1) := by fun_prop
  exact (PolyT.cond' hc ha hb).congr (fun p => by
    cases ownerScan p.1.1 p.1.2.1 p.2.2.1 <;> rfl)

/-- Imported bounded fold theorem applied to the exact existing GIR fold.
Prefix growth is charged in encoded input length, not integer magnitude.
The input includes every term; no precomputed ownership flags. -/
theorem ownedScanFold_poly :
    PolyT (fun p : Input =>
      ownedScanFold p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold ownedScanFold
  refine PolyT.foldl_add (g := fun (p : Input) (a : SignedTotals) (t : Term) =>
    if ownerScan p.1 p.2.1 t.1 then a.addInt t.2 else a)
    (by fun_prop) (by fun_prop) callback_poly
    ⟨fun n => n + 4, PB.id'.add (PB.const 4), ?_⟩
  intro p a t ht
  have hmem := len_le_of_mem ht
  rw [len_pair] at hmem
  have hinput : len p.2.2.1 ≤ len p := by
    exact (encoded_fst_le p.2.2.1 p.2.2.2).trans
      ((encoded_snd_le p.2.1 p.2.2).trans (encoded_snd_le p.1 p.2))
  have hstep := addInt_len a t.2
  cases h : ownerScan p.1 p.2.1 t.1 <;> simp [h] <;> omega

theorem ownedTotals_poly :
    PolyT (fun p : Input => ownedTotals p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  ownedScanFold_poly.congr fun p => ownedScanFold_eq _ _ _ _

#print axioms ownerScan_poly
#print axioms addInt_len
#print axioms callback_poly
#print axioms ownedScanFold_poly
#print axioms ownedTotals_poly
end GIR.Complexity.PolyTOwnedFold
