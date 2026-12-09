import GIR.Algebra.OwnershipQuotient
import GIR.Algebra.ResourceInterpretation

namespace GIR.Algebra

/-- Discarding an over-cap term cannot increase absolute coefficient mass. -/
theorem ownerInsert_mass (c a : Nat) (e : Exponent) (z : Int) (p : Poly) :
    coefficientMass (quotientInsert c a e z p) ≤ z.natAbs + coefficientMass p := by
  cases h : ownerKey c a e with
  | none => simp [quotientInsert,h]
  | some k => simpa [quotientInsert,h] using coefficientMass_insert k z p

theorem ownerRow_mass (c a : Nat) (e : Exponent) (z : Int) (q acc : Poly) :
    coefficientMass (q.foldl (fun b t =>
      quotientInsert c a (List.zipWith (·+·) e t.1) (z*t.2) b) acc) ≤
      coefficientMass acc + z.natAbs*coefficientMass q := by
  induction q generalizing acc with
  | nil => simp [coefficientMass]
  | cons t q ih =>
    rcases t with ⟨f,v⟩
    simp only [List.foldl_cons,coefficientMass,Nat.mul_add]
    have h := ih (quotientInsert c a (List.zipWith (·+·) e f) (z*v) acc)
    have hi := ownerInsert_mass c a (List.zipWith (·+·) e f) (z*v) acc
    rw [Int.natAbs_mul] at hi
    omega

theorem ownerFold_mass (c a : Nat) (p q acc : Poly) :
    coefficientMass (p.foldl (fun b t => q.foldl (fun d v =>
      quotientInsert c a (List.zipWith (·+·) t.1 v.1) (t.2*v.2) d) b) acc) ≤
      coefficientMass acc + coefficientMass p*coefficientMass q := by
  induction p generalizing acc with
  | nil => simp [coefficientMass]
  | cons t p ih =>
    rcases t with ⟨e,z⟩
    simp only [List.foldl_cons,coefficientMass,Nat.add_mul]
    have h := ih (q.foldl (fun d t => quotientInsert c a (List.zipWith (·+·) e t.1) (z*t.2) d) acc)
    have hr := ownerRow_mass c a e z q acc
    omega

theorem ownerMul_mass (c a : Nat) (p q : Poly) :
    coefficientMass (quotientMul c a p q) ≤ coefficientMass p*coefficientMass q := by
  exact Nat.le_trans (ownerFold_mass c a p q []) (by simp [coefficientMass])

theorem owner_mass_interpretation (c a : Nat) :
    Interpretation (ownerAlgebra c a) massAlgebra (fun p n => coefficientMass p ≤ n) := by
  constructor
  · exact Nat.le_refl _
  · intro w z
    simpa [coefficientMass,ownerAlgebra,massAlgebra] using ownerInsert_mass c a (List.replicate w 0) z []
  · intro e z p n hp
    exact Nat.le_trans (ownerInsert_mass c a e z p) (Nat.add_le_add_left hp _)
  · intro p n q m hp hq
    exact Nat.le_trans (coefficientMass_add p q) (Nat.add_le_add hp hq)
  · intro p n hp
    change coefficientMass (neg p) ≤ n
    rwa [coefficientMass_neg]
  · intro p n q m hp hq
    exact Nat.le_trans (ownerMul_mass c a p q) (Nat.mul_le_mul hp hq)

private theorem mass_append (p q : Poly) : coefficientMass (p++q) = coefficientMass p + coefficientMass q := by
  induction p with
  | nil => simp [coefficientMass]
  | cons t p ih => rcases t with ⟨e,z⟩; simp [coefficientMass,ih,Nat.add_assoc]

private theorem mass_take (p : Poly) (j : Nat) : coefficientMass (p.take j) ≤ coefficientMass p := by
  have h := mass_append (p.take j) (p.drop j)
  rw [List.take_append_drop] at h
  omega

/-- Every intermediate prefix of a row, including a partially processed
outer fold. The current row is charged separately from completed rows. -/
theorem ownerMul_partial_row_mass (c a : Nat) (p q rest : Poly) (e : Exponent) (z : Int)
    (j : Nat) :
    coefficientMass ((q.take j).foldl (fun b t =>
      quotientInsert c a (List.zipWith (·+·) e t.1) (z*t.2) b)
      (quotientMul c a p q)) ≤ coefficientMass (p ++ (e,z)::rest)*coefficientMass q := by
  have hr := ownerRow_mass c a e z (q.take j) (quotientMul c a p q)
  have hm := ownerMul_mass c a p q
  have ht := Nat.mul_le_mul_left z.natAbs (mass_take q j)
  rw [mass_append,coefficientMass,Nat.add_mul,Nat.add_mul]
  omega

/-- A coefficient of the partially accumulated row fits a magnitude slot
whenever the full unsigned mass budget fits that slot. -/
theorem ownerMul_partial_row_width (c a : Nat) (p q rest : Poly) (e : Exponent) (z : Int)
    (j b : Nat) (t : Exponent × Int)
    (ht : t ∈ (q.take j).foldl (fun d (f,v) =>
      quotientInsert c a (List.zipWith (·+·) e f) (z*v) d) (quotientMul c a p q))
    (hb : coefficientMass (p ++ (e,z)::rest)*coefficientMass q < 2^b) :
    t.2.natAbs < 2^b :=
  Nat.lt_of_le_of_lt (Nat.le_trans (storedCoefficient_le_mass _ t.1 t.2 ht)
    (ownerMul_partial_row_mass c a p q rest e z j)) hb

/-- Prefix of native addition, including the initial accumulator. -/
theorem add_prefix_mass (p q : Poly) (j : Nat) :
    coefficientMass (add p (q.take j)) ≤ coefficientMass p + coefficientMass q :=
  Nat.le_trans (coefficientMass_add p (q.take j)) (Nat.add_le_add_left (mass_take q j) _)

#print axioms owner_mass_interpretation
#print axioms ownerMul_partial_row_width
end GIR.Algebra
