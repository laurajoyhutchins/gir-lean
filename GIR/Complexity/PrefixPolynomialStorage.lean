import GIR.Complexity.ScheduledBatchVolume
import GIR.Algebra.PolynomialSupport
import Mathlib.Tactic

/-! Storage of actual canonical term records at sparse-product loop
boundaries. The mass envelope uses the full operands, never the final
cancelled result. Raw instruction prefixes inside an insertion machine
still require its operational trace contract. -/
namespace GIR.Complexity.PrefixPolynomialStorage
open GIR.Counting
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ProgramEncoding BatchVolume BatchVolumeArithmetic

theorem mass_append (p q : Poly) :
    coefficientMass (p++q) = coefficientMass p+coefficientMass q := by
  induction p with
  | nil => simp [coefficientMass]
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    simp only [List.cons_append,coefficientMass,ih]
    omega

theorem mass_take_le (p : Poly) (i : Nat) :
    coefficientMass (p.take i) ≤ coefficientMass p := by
  have h := mass_append (p.take i) (p.drop i)
  rw [List.take_append_drop] at h
  omega

private theorem take_keysWithin (p : Poly) (i : Nat) (P : Exponent → Prop)
    (h : KeysWithin P p) : KeysWithin P (p.take i) := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  exact h _ (List.mem_map.mpr ⟨t,List.mem_of_mem_take ht,rfl⟩)

/-- The exact nested multiplication accumulator after complete rows and
a prefix of the next row. A split of the left operand locates the active
row without introducing a different multiplication algorithm. -/
def rowPrefix (done : Poly) (e : Exponent) (c : Int) (q : Poly) (j : Nat) : Poly :=
  (q.take j).foldl (fun b (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) b)
    (mul done q)

theorem rowPrefix_mass (done rest : Poly) (e : Exponent) (c : Int)
    (q : Poly) (j : Nat) :
    coefficientMass (rowPrefix done e c q j) ≤
      coefficientMass (done++(e,c)::rest)*coefficientMass q := by
  unfold rowPrefix
  calc
    _ ≤ coefficientMass (mul done q)+c.natAbs*coefficientMass (q.take j) :=
      coefficientMass_mulRow _ _ _ _
    _ ≤ coefficientMass done*coefficientMass q+c.natAbs*coefficientMass q :=
      Nat.add_le_add (coefficientMass_mul done q)
        (Nat.mul_le_mul_left _ (mass_take_le q j))
    _ = (coefficientMass done+c.natAbs)*coefficientMass q := by rw [Nat.add_mul]
    _ ≤ _ := by
      rw [mass_append]
      simp only [coefficientMass]
      apply Nat.mul_le_mul_right
      omega

theorem rowPrefix_support (u D E : Nat) (done rest : Poly)
    (e : Exponent) (c : Int) (q : Poly) (j : Nat)
    (hp : KeysWithin (BoundedKey u D) (done++(e,c)::rest))
    (hq : KeysWithin (BoundedKey u E) q) :
    KeysWithin (BoundedKey u (D+E)) (rowPrefix done e c q j) ∧
      (keys (rowPrefix done e c q j)).Nodup := by
  have hd : KeysWithin (BoundedKey u D) done := by
    intro f hf
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
    exact hp _ (List.mem_map.mpr ⟨t,List.mem_append.mpr (Or.inl ht),rfl⟩)
  have he : BoundedKey u D e :=
    hp _ (List.mem_map.mpr ⟨(e,c),List.mem_append.mpr (Or.inr (by simp)),rfl⟩)
  have ht := take_keysWithin q j _ hq
  unfold rowPrefix
  exact ⟨keysWithin_mulRow _ _ _ _ _
    (keysWithin_mul_bounded _ _ _ _ _ hd hq)
    (fun f hf => boundedKey_zip _ _ _ _ _ he (ht _ hf)),
    keys_mulRow_nodup _ _ _ _ (keys_mul_nodup _ _)⟩

/-- Actual variable-length canonical record encoding, shared with the
producer and consumer. This is not the legacy fixed-width slot model. -/
def encodedPoly (p : Poly) : List Bool :=
  encodeRecords ((p.map (termWords binaryNat)).map TermWords.payload)

theorem encodedPoly_length_le (u D B : Nat) (p : Poly)
    (hk : KeysWithin (BoundedKey u D) p) (hn : (keys p).Nodup)
    (hm : coefficientMass p ≤ 2^B) :
    (encodedPoly p).length ≤
      1+(2*termPayload u (upperExponent D+1) (B+1)+2)*(D+1)^u := by
  have hlen := bounded_support_length_le u D p hn hk
  let ws := p.map (termWords binaryNat)
  let C := termPayload u (upperExponent D+1) (B+1)
  have hterm : ∀ w ∈ ws, w.payload.length ≤ C := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    rcases t with ⟨e,c⟩
    have he := hk e (List.mem_map.mpr ⟨(e,c),ht,rfl⟩)
    have hc := (storedCoefficient_le_mass p e c ht).trans hm
    apply term_length_le
    refine ⟨binaryNat_length_le hc,?_,?_⟩
    · simpa [termWords] using Nat.le_of_eq he.1
    · intro coord hcoord
      change coord ∈ e.map binaryNat at hcoord
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hcoord
      exact binaryNat_length_le ((he.2 x hx).trans (le_two_pow_upperExponent D))
  have hsum := sum_le_count_mul ws (fun w => w.payload.length) C hterm
  have hws : ws.length ≤ (D+1)^u := by simpa [ws] using hlen
  have hmul := Nat.mul_le_mul_right C hws
  unfold encodedPoly
  change (encodeRecords (ws.map TermWords.payload)).length ≤ _
  rw [encodeRecords_length,List.map_map,List.length_map]
  simp only [Function.comp_def] at *
  change 2*(ws.map (fun w => w.payload.length)).sum+2*ws.length+1 ≤
    1+(2*C+2)*(D+1)^u
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

/-- Storage bound at every completed multiplication insertion, even
inside a partial row and even when the final result cancels to zero. -/
theorem rowPrefix_encoded_le (u D E B : Nat)
    (done rest : Poly) (e : Exponent) (c : Int) (q : Poly) (j : Nat)
    (hp : KeysWithin (BoundedKey u D) (done++(e,c)::rest))
    (hq : KeysWithin (BoundedKey u E) q)
    (hm : coefficientMass (done++(e,c)::rest)*coefficientMass q ≤ 2^B) :
    (encodedPoly (rowPrefix done e c q j)).length ≤
      1+(2*termPayload u (upperExponent (D+E)+1) (B+1)+2)*(D+E+1)^u := by
  obtain ⟨hk,hn⟩ := rowPrefix_support u D E done rest e c q j hp hq
  exact encodedPoly_length_le _ _ _ _ hk hn ((rowPrefix_mass done rest e c q j).trans hm)

/-- The full-row boundary is included, including empty operands. -/
theorem completeRows_encoded_le (u D E B : Nat) (p q : Poly) (i : Nat)
    (hp : KeysWithin (BoundedKey u D) p)
    (hq : KeysWithin (BoundedKey u E) q)
    (hm : coefficientMass p*coefficientMass q ≤ 2^B) :
    (encodedPoly (mul (p.take i) q)).length ≤
      1+(2*termPayload u (upperExponent (D+E)+1) (B+1)+2)*(D+E+1)^u := by
  apply encodedPoly_length_le
  · exact keysWithin_mul_bounded _ _ _ _ _ (take_keysWithin p i _ hp) hq
  · exact keys_mul_nodup _ _
  · exact (coefficientMass_mul _ _).trans
      ((Nat.mul_le_mul_right _ (mass_take_le p i)).trans hm)

#print axioms mass_append
#print axioms mass_take_le
#print axioms rowPrefix_mass
#print axioms rowPrefix_support
#print axioms encodedPoly_length_le
#print axioms rowPrefix_encoded_le
#print axioms completeRows_encoded_le
end GIR.Complexity.PrefixPolynomialStorage
