import GIR.Complexity.Representation.PolyTOwnedFold
import GIR.Complexity.Representation.FinalizationBudget

/-! Typed batch consumer. The producer must supply these actual batches;
this certificate does not charge their generation or input decoding. -/
namespace GIR.Complexity.PolyTBatchConsumer
open Groundwork GIR.Algebra PolyTSignedTotals PolyTOwnedFold

abbrev Batch := Nat × Poly
abbrev Input := Nat × List Batch × SignedTotals

def consume (cap : Nat) (bs : List Batch) (a : SignedTotals) : SignedTotals :=
  bs.foldl (fun acc b => ownedScanFold cap b.1 b.2 acc) a

theorem consume_value (cap : Nat) (bs : List Batch) (a : SignedTotals) :
    (consume cap bs a).value = a.value +
      (bs.map (fun b => ((b.2.filter fun t => owner cap t.1 == some b.1).map Prod.snd).sum)).sum := by
  induction bs generalizing a with
  | nil => simp [consume]
  | cons b bs ih =>
    change (consume cap bs (ownedScanFold cap b.1 b.2 a)).value = _
    rw [ih, ownedScanFold_value]
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem fold_growth (cap axis : Nat) (p : Poly) (a : SignedTotals)
    (B : Nat) (h : ∀ t ∈ p, len t.2 + 4 ≤ B) :
    len (ownedScanFold cap axis p a) ≤ len a + p.length * B := by
  induction p generalizing a with
  | nil => simp [ownedScanFold]
  | cons t ts ih =>
    let next := if ownerScan cap axis t.1 then a.addInt t.2 else a
    have hn : len next ≤ len a + B := by
      have ht := h t List.mem_cons_self
      have hz := addInt_len a t.2
      dsimp [next]
      split <;> omega
    have hi := ih next (fun u hu => h u (List.mem_cons_of_mem _ hu))
    change len (ownedScanFold cap axis ts next) ≤ _
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem batch_growth (cap : Nat) (b : Batch) (a : SignedTotals) :
    len (ownedScanFold cap b.1 b.2 a) ≤ len a + (len b + 4)^2 := by
  have hpoly : len b.2 ≤ len b := encoded_snd_le b.1 b.2
  have h := fold_growth cap b.1 b.2 a (len b+4) (by
    intro t ht
    have hm := len_le_of_mem ht
    rw [len_pair] at hm
    omega)
  have hl : b.2.length ≤ len b+4 :=
    (length_le_len _).trans (by omega)
  have hp := Nat.mul_le_mul_right (len b+4) hl
  rw [pow_two]
  omega

theorem consume_poly :
    PolyT (fun p : Input => consume p.1 p.2.1 p.2.2) := by
  unfold consume
  refine PolyT.foldl_add (g := fun (p : Input) (a : SignedTotals) (b : Batch) =>
    ownedScanFold p.1 b.1 b.2 a) (by fun_prop) (by fun_prop) ?_
    ⟨fun n => (n+4)^2, (PB.id'.add (PB.const 4)).pow 2, ?_⟩
  · exact PolyT.comp (g := fun p : Input × SignedTotals × Batch =>
      (p.1.1, p.2.2.1, p.2.2.2, p.2.1)) ownedScanFold_poly (by fun_prop)
  · intro p a b hb
    have hm := len_le_of_mem hb
    have hp : len p.2.1 ≤ len p := by
      exact (encoded_fst_le p.2.1 p.2.2).trans (encoded_snd_le p.1 p.2)
    have h := batch_growth p.1 b a
    have hle : len b+4 ≤ len p+4 := by omega
    have hpow := Nat.pow_le_pow_left hle 2
    change len (ownedScanFold p.1 b.1 b.2 a) ≤ len a + (len p+4)^2
    exact h.trans (Nat.add_le_add_left hpow _)

/-- Finalization is natural subtraction, not an assertion that every
individual contraction has nonnegative value. -/
def finalize (a : SignedTotals) : Nat := a.positive - a.negative

theorem finalize_poly : PolyT finalize := by
  apply PolyT.of_wd (f := fun p : Nat × Nat => p.1 - p.2)
    (by fun_prop) (fun a : SignedTotals => (a.positive,a.negative))
  · intro a; rfl
  · intro a; rfl

theorem finalize_exact (a : SignedTotals) (hn : 0 ≤ a.value) :
    (finalize a : Int) = a.value := by
  have h : a.negative ≤ a.positive := by
    unfold SignedTotals.value at hn
    omega
  exact FinalizationBudget.signed_difference _ _ h

theorem count_poly : PolyT (fun p : Input => finalize (consume p.1 p.2.1 p.2.2)) :=
  PolyT.comp finalize_poly consume_poly

#print axioms consume_value
#print axioms batch_growth
#print axioms consume_poly
#print axioms finalize_poly
#print axioms finalize_exact
#print axioms count_poly
end GIR.Complexity.PolyTBatchConsumer
