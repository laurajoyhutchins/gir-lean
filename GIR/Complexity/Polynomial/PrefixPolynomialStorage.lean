import GIR.Complexity.Representation.ScheduledBatchVolume
import GIR.Algebra.PolynomialSupport
import Lean.Elab.Tactic.Omega

/-! Storage of actual canonical term records at sparse-product loop
boundaries. The mass envelope uses the full operands, never the final
cancelled result. Raw instruction prefixes inside an insertion machine
still require its operational trace contract. -/
namespace GIR.Complexity.PrefixPolynomialStorage
open GIR.Algebra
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
  have hsum' : (ws.map (fun w => w.payload.length)).sum ≤ (D+1)^u*C := hsum.trans hmul
  unfold encodedPoly
  change (encodeRecords (ws.map TermWords.payload)).length ≤ _
  rw [encodeRecords_length,List.map_map,List.length_map]
  simp only [Function.comp_def] at *
  change 2*(ws.map (fun w => w.payload.length)).sum+2*ws.length+1 ≤
    1+(2*C+2)*(D+1)^u
  rw [Nat.add_mul,Nat.mul_assoc, Nat.mul_comm C ((D+1)^u)]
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

/-- Storage of a live list of canonical polynomials, including its outer
record framing. This permits retaining all factors, without claiming
that a particular machine has already implemented the storage layout. -/
def encodedPolys (ps : List Poly) : List Bool :=
  encodeRecords (ps.map encodedPoly)

theorem encodedPolys_length_le (u D B R : Nat) (ps : List Poly)
    (hR : ps.length ≤ R)
    (h : ∀ p ∈ ps, KeysWithin (BoundedKey u D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^B) :
    (encodedPolys ps).length ≤
      1+(2*(1+(2*termPayload u (upperExponent D+1) (B+1)+2)*(D+1)^u)+2)*R := by
  let C := 1+(2*termPayload u (upperExponent D+1) (B+1)+2)*(D+1)^u
  have hs := sum_le_count_mul ps (fun p => (encodedPoly p).length) C (by
    intro p hp
    exact encodedPoly_length_le _ _ _ _ (h p hp).1 (h p hp).2.1 (h p hp).2.2)
  have hm := Nat.mul_le_mul_right C hR
  have hs' := hs.trans hm
  unfold encodedPolys
  rw [encodeRecords_length,List.map_map,List.length_map]
  change 2*(ps.map (fun p => (encodedPoly p).length)).sum+2*ps.length+1 ≤ 1+(2*C+2)*R
  rw [Nat.add_mul,Nat.mul_assoc, Nat.mul_comm C R]
  omega

/-- Exact optional-polynomial accumulation used at assignment boundaries.
Rejected assignments add nothing. The induction charges absolute mass,
so it applies to every prefix regardless of cancellation. -/
def sumPrefix (emit : α → Option Poly) (xs : List α) (i : Nat) : Poly :=
  (xs.take i).foldl (fun a x => match emit x with
    | none => a
    | some p => add a p) []

private theorem sumFold_mass (emit : α → Option Poly) (xs : List α)
    (acc : Poly) (C : Nat)
    (h : ∀ x ∈ xs, ∀ p, emit x = some p → coefficientMass p ≤ C) :
    coefficientMass (xs.foldl (fun a x => match emit x with
      | none => a
      | some p => add a p) acc) ≤ coefficientMass acc+xs.length*C := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    have ht := fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases he : emit x with
    | none =>
      have hr := ih acc ht
      simp only [List.foldl_cons,he,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    | some p =>
      have hr := ih (add acc p) ht
      have hm := coefficientMass_add acc p
      have hp := h x (by simp) p he
      simp only [List.foldl_cons,he,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

theorem sumPrefix_encoded_le (u D B C : Nat) (emit : α → Option Poly)
    (xs : List α) (i : Nat)
    (h : ∀ x ∈ xs, ∀ p, emit x = some p →
      KeysWithin (BoundedKey u D) p ∧ coefficientMass p ≤ C)
    (hm : xs.length*C ≤ 2^B) :
    (encodedPoly (sumPrefix emit xs i)).length ≤
      1+(2*termPayload u (upperExponent D+1) (B+1)+2)*(D+1)^u := by
  have hk : KeysWithin (BoundedKey u D) (sumPrefix emit xs i) ∧
      (keys (sumPrefix emit xs i)).Nodup := by
    unfold sumPrefix
    apply foldl_preserves _ (fun a => KeysWithin (BoundedKey u D) a ∧ (keys a).Nodup)
    · simp [KeysWithin,keys]
    · intro x hx a ha
      cases he : emit x with
      | none => exact ha
      | some p =>
        exact ⟨keysWithin_add _ _ _ ha.1 (h x (List.mem_of_mem_take hx) p he).1,
          keys_add_nodup _ _ ha.2⟩
  have hmass := sumFold_mass emit (xs.take i) [] C
    (fun x hx p he => (h x (List.mem_of_mem_take hx) p he).2)
  have hlen : (xs.take i).length ≤ xs.length := by simp
  have hprod := Nat.mul_le_mul_right C hlen
  apply encodedPoly_length_le _ _ _ _ hk.1 hk.2
  change coefficientMass ((xs.take i).foldl (fun a x => match emit x with
    | none => a | some p => add a p) []) ≤ 2^B
  simp only [coefficientMass,Nat.zero_add] at hmass
  exact hmass.trans (hprod.trans hm)

/-- Support and mass admission at the actual next admitted assignment.
The prefix includes rejected assignments but they make no contribution.
Charge the pending polynomial BEFORE cancellation, not just the mass
of the resulting accumulator. -/
theorem sumNext_admission (u D B C : Nat) (emit : α → Option Poly)
    (pre : List α) (x : α) (rest : List α) (q : Poly)
    (h : ∀ y ∈ pre++x::rest, ∀ p, emit y = some p →
      KeysWithin (BoundedKey u D) p ∧ coefficientMass p ≤ C)
    (hx : emit x = some q)
    (hm : (pre++x::rest).length*C ≤ 2^B) :
    let a := sumPrefix emit pre pre.length
    KeysWithin (BoundedKey u D) a ∧ (keys a).Nodup ∧
      KeysWithin (BoundedKey u D) q ∧ coefficientMass a+coefficientMass q ≤ 2^B := by
  dsimp only
  have hpre : ∀ y ∈ pre, ∀ p, emit y = some p →
      KeysWithin (BoundedKey u D) p ∧ coefficientMass p ≤ C :=
    fun y hy p he => h y (List.mem_append.mpr (Or.inl hy)) p he
  have hq := h x (List.mem_append.mpr (Or.inr (by simp))) q hx
  unfold sumPrefix
  rw [List.take_length]
  have hk : KeysWithin (BoundedKey u D)
      (pre.foldl (fun a y => match emit y with
        | none => a
        | some p => add a p) []) ∧
      (keys (pre.foldl (fun a y => match emit y with
        | none => a
        | some p => add a p) [])).Nodup := by
    apply foldl_preserves _ (fun a => KeysWithin (BoundedKey u D) a ∧ (keys a).Nodup)
    · simp [KeysWithin,keys]
    · intro y hy a ha
      cases he : emit y with
      | none => exact ha
      | some p =>
        exact ⟨keysWithin_add _ _ _ ha.1 (hpre y hy p he).1,
          keys_add_nodup _ _ ha.2⟩
  have ha := sumFold_mass emit pre [] C (fun y hy p he => (hpre y hy p he).2)
  simp only [coefficientMass,Nat.zero_add] at ha
  have hn : pre.length+1 ≤ (pre++x::rest).length := by
    simp only [List.length_append,List.length_cons]
    omega
  have htotal := (Nat.mul_le_mul_right C hn).trans hm
  rw [Nat.add_mul,Nat.one_mul] at htotal
  exact ⟨hk.1,hk.2,hq.1,(Nat.add_le_add ha hq.2).trans htotal⟩

/-- The actual optional fold, without evaluating an emitted polynomial
for a rejected assignment. This equality identifies the controller's
running accumulator and the already existing storage theorem. -/
theorem sumPrefix_all (emit : α → Option Poly) (xs : List α) :
    sumPrefix emit xs xs.length =
      xs.foldl (fun a x => match emit x with
        | none => a
        | some p => add a p) [] := by
  simp [sumPrefix]

#print axioms sumNext_admission
#print axioms sumPrefix_all

#print axioms encodedPolys_length_le
#print axioms sumPrefix_encoded_le
#print axioms mass_append
#print axioms mass_take_le
#print axioms rowPrefix_mass
#print axioms rowPrefix_support
#print axioms encodedPoly_length_le
#print axioms rowPrefix_encoded_le
#print axioms completeRows_encoded_le
end GIR.Complexity.PrefixPolynomialStorage
