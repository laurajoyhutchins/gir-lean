import GIR.Algebra.OwnershipMass
import GIR.Complexity.Polynomial.OwnershipResourceReceipt
import GIR.Complexity.Representation.StorageAccounting

namespace GIR.Complexity
open GIR.Algebra GIR.Counting GIR.Scheme GIR.RobustRetrieval

/-- The retained key has exactly a+1 coordinates, each at most c+1. -/
theorem ownerKeys_shape (c a : Nat) (k : Exponent) (hk : k ∈ ownerKeys c a) :
    k.length = a+1 ∧ ∀ n ∈ k, n ≤ c+1 := by
  induction a generalizing k with
  | zero =>
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hk
    have h := List.mem_range.mp hd
    simp; omega
  | succ a ih =>
    obtain ⟨d,hd,hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
    have h := ih t ht
    have hd' := List.mem_range.mp hd
    constructor
    · simp [h.1,Nat.add_comm]
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · omega
      · exact h.2 n hn

/-- The original #8 encoder is lossless for legal quotient operands whose
coefficient mass fits the supplied magnitude width. -/
theorem ownerStorage_roundtrip (c a b B : Nat) (p : Poly)
    (hp : OwnerStorage c a p) (hb : c+1 < 2^b) (hB : coefficientMass p < 2^B) :
    (p.map (encodeTerm b B)).map decodeTerm = p := by
  apply decode_encodePoly
  intro t ht
  refine ⟨?_,Nat.lt_of_le_of_lt (storedCoefficient_le_mass p t.1 t.2 ht) hB⟩
  intro n hn
  exact Nat.lt_of_le_of_lt ((ownerKeys_shape c a t.1 (hp.2 t ht)).2 n hn) hb

theorem ownerStorage_cells (c a b B : Nat) (p : Poly) (hp : OwnerStorage c a p) :
    polyCells (p.map (encodeTerm b B)) ≤ ((b+1)*(a+1)+B+3)*ownerSlots c a+1 := by
  have h := encodePoly_cells b B (a+1) p (fun t ht => Nat.le_of_eq (ownerKeys_shape c a t.1 (hp.2 t ht)).1)
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ownerStorage_length hp)) 1)

/-- Replace the projected insertion's equality scan with the existing
encoded comparison receipt. Projection, encoding construction, signed
arithmetic and copying are still outside this receipt. -/
def encodedOwnerInsert (c a b : Nat) (e : Exponent) (z : Int) (p : Poly) : Poly × Nat :=
  match GIR.Algebra.OwnershipQuotient.project c a e with
  | none => (p,0)
  | some k => encodedInsertReceipt b k z p

theorem encodedOwnerInsert_value (c a b : Nat) (e : Exponent) (z : Int) (p : Poly)
    (hp : OwnerStorage c a p) (hb : c+1 < 2^b) :
    (encodedOwnerInsert c a b e z p).1 = quotientInsert c a e z p := by
  cases h : GIR.Algebra.OwnershipQuotient.project c a e with
  | none => simp [encodedOwnerInsert,quotientInsert,h]
  | some k =>
    simp only [encodedOwnerInsert,quotientInsert,h]
    apply encodedInsertReceipt_value
    · intro n hn
      exact Nat.lt_of_le_of_lt ((ownerKeys_shape c a k (ownerKey_mem c a e k h)).2 n hn) hb
    · intro t ht n hn
      exact Nat.lt_of_le_of_lt ((ownerKeys_shape c a t.1 (hp.2 t ht)).2 n hn) hb

def comparisonFactor (a b : Nat) : Nat := (b+2)*(a+1)+2

theorem encodedOwnerInsert_bound (c a b : Nat) (e : Exponent) (z : Int) (p : Poly)
    (hp : OwnerStorage c a p) (hb : c+1 < 2^b) :
    OwnerStorage c a (encodedOwnerInsert c a b e z p).1 ∧
      (encodedOwnerInsert c a b e z p).2 ≤ comparisonFactor a b * (ownerSlots c a+1) := by
  refine ⟨?_,?_⟩
  · rw [encodedOwnerInsert_value c a b e z p hp hb]
    exact (ownerStorage_interpretation c a).insert e z [] p hp
  · cases h : GIR.Algebra.OwnershipQuotient.project c a e with
    | none => simp [encodedOwnerInsert,h]
    | some k =>
      simp only [encodedOwnerInsert,h]
      have hc := encodedInsertReceipt_cost b k z p
      rw [(ownerKeys_shape c a k (ownerKey_mem c a e k h)).1] at hc
      exact Nat.le_trans hc (Nat.mul_le_mul_left _ (Nat.add_le_add_right (ownerStorage_length hp) 1))

/-- The common mass interpreter also bounds the quotient's actual output. -/
theorem ownerContraction_mass (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask) :
    coefficientMass (contractionWith (ownerAlgebra cap axis) s eta gamma axis m) ≤
      contractionMassSummary s eta gamma axis m :=
  contractionWith_related (owner_mass_interpretation cap axis) s eta gamma axis m

/-- A complete contraction's framed output fits the existing #8 encoding.
This is a serialized value bound, not simultaneous live machine space. -/
theorem ownerContraction_encoding (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask)
    (b B : Nat) (hb : cap+1 < 2^b) (hB : contractionMassSummary s eta gamma axis m < 2^B) :
    let p := contractionWith (ownerAlgebra cap axis) s eta gamma axis m
    (p.map (encodeTerm b B)).map decodeTerm = p ∧
    polyCells (p.map (encodeTerm b B)) ≤ ((b+1)*(axis+1)+B+3)*ownerSlots cap axis+1 := by
  dsimp only
  have hp := contractionWith_related (ownerStorage_interpretation cap axis) s eta gamma axis m
  exact ⟨ownerStorage_roundtrip cap axis b B _ hp hb (Nat.lt_of_le_of_lt (ownerContraction_mass s eta gamma axis cap m) hB),
    ownerStorage_cells cap axis b B _ hp⟩

#print axioms ownerKeys_shape
#print axioms encodedOwnerInsert_bound
#print axioms ownerContraction_encoding
end GIR.Complexity
