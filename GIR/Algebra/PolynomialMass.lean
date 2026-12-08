import GIR.Algebra.CoefficientAlgebra

/-! Physical coefficient mass for GIR's actual sparse signed list.
This adapts the represented-product induction from the historical research
to exact signed integers. It counts every stored entry, even if input keys
are duplicated. Cancellation can only decrease the bound. -/
namespace GIR.Counting

/-- L1 mass of stored signed coefficients, not the signed sum at one. -/
def coefficientMass : Poly → Nat
  | [] => 0
  | (_, c) :: rest => c.natAbs + coefficientMass rest

/-- The recursive stored-coefficient mass equals the sum of the absolute
values of every stored entry, including repeated exponent vectors. -/
theorem coefficientMass_eq_sum_natAbs (p : Poly) :
    coefficientMass p = (p.map fun t => t.2.natAbs).sum := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    simpa [coefficientMass] using congrArg (c.natAbs + ·) ih

#print axioms coefficientMass_eq_sum_natAbs

theorem coefficientMass_insert (e : Exponent) (c : Int) (p : Poly) :
    coefficientMass (insertTerm e c p) ≤ c.natAbs + coefficientMass p := by
  induction p with
  | nil =>
    by_cases h : c = 0 <;> simp [insertTerm, coefficientMass, h]
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    by_cases h : e = f
    · subst f
      have ht := Int.natAbs_add_le c v
      by_cases hz : c+v = 0
      · simp [insertTerm, coefficientMass, hz] <;> omega
      · simp [insertTerm, coefficientMass, hz] <;> omega
    · simp [insertTerm, coefficientMass, h] <;> omega

theorem coefficientMass_add (p q : Poly) :
    coefficientMass (add p q) ≤ coefficientMass p + coefficientMass q := by
  unfold add
  induction q generalizing p with
  | nil => simp [coefficientMass]
  | cons t q ih =>
    rcases t with ⟨e,c⟩
    simp only [List.foldl_cons, coefficientMass]
    have h₁ := ih (insertTerm e c p)
    have h₂ := coefficientMass_insert e c p
    calc
      _ ≤ coefficientMass (insertTerm e c p) + coefficientMass q := h₁
      _ ≤ _ := by omega

theorem coefficientMass_neg (p : Poly) :
    coefficientMass (neg p) = coefficientMass p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    change (-c).natAbs + coefficientMass (neg p) = c.natAbs + coefficientMass p
    simp [ih]

theorem coefficientMass_scalar (u : Nat) (z : Int) :
    coefficientMass (scalar u z) = z.natAbs := by
  by_cases h : z = 0 <;> simp [scalar, insertTerm, coefficientMass, h]

/-- Bound the intermediate accumulator after any row or row prefix. -/
theorem coefficientMass_mulRow (e : Exponent) (c : Int) (q acc : Poly) :
    coefficientMass (q.foldl (fun a (f,v) =>
      insertTerm (List.zipWith (·+·) e f) (c*v) a) acc) ≤
      coefficientMass acc + c.natAbs * coefficientMass q := by
  induction q generalizing acc with
  | nil => simp [coefficientMass]
  | cons t q ih =>
    rcases t with ⟨f,v⟩
    simp only [List.foldl_cons, coefficientMass, Nat.mul_add]
    have h₁ := ih (insertTerm (List.zipWith (·+·) e f) (c*v) acc)
    have h₂ := coefficientMass_insert (List.zipWith (·+·) e f) (c*v) acc
    rw [Int.natAbs_mul] at h₂
    calc
      _ ≤ coefficientMass (insertTerm (List.zipWith (·+·) e f) (c*v) acc) +
          c.natAbs * coefficientMass q := h₁
      _ ≤ _ := by omega

/-- Bound the intermediate accumulator after any number of complete rows. -/
theorem coefficientMass_mulFold (p q acc : Poly) :
    coefficientMass (p.foldl (fun a (e,c) =>
      q.foldl (fun b (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) b) a) acc) ≤
      coefficientMass acc + coefficientMass p * coefficientMass q := by
  induction p generalizing acc with
  | nil => simp [coefficientMass]
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    simp only [List.foldl_cons, coefficientMass, Nat.add_mul]
    have h₁ := ih (q.foldl (fun b (f,v) =>
      insertTerm (List.zipWith (·+·) e f) (c*v) b) acc)
    have h₂ := coefficientMass_mulRow e c q acc
    calc
      _ ≤ coefficientMass (q.foldl (fun b (f,v) =>
          insertTerm (List.zipWith (·+·) e f) (c*v) b) acc) +
            coefficientMass p * coefficientMass q := h₁
      _ ≤ _ := by omega

theorem coefficientMass_mul (p q : Poly) :
    coefficientMass (mul p q) ≤ coefficientMass p * coefficientMass q := by
  simpa [mul, coefficientMass] using coefficientMass_mulFold p q []

theorem coefficientMass_productFold (ps : List Poly) (acc : Poly) :
    coefficientMass (ps.foldl mul acc) ≤
      coefficientMass acc * (ps.map coefficientMass).prod := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    calc
      _ ≤ coefficientMass (mul acc p) * (ps.map coefficientMass).prod := ih _
      _ ≤ (coefficientMass acc * coefficientMass p) * (ps.map coefficientMass).prod :=
        Nat.mul_le_mul_right _ (coefficientMass_mul acc p)
      _ = _ := Nat.mul_assoc _ _ _

theorem coefficientMass_product (u : Nat) (ps : List Poly) :
    coefficientMass (product u ps) ≤ (ps.map coefficientMass).prod := by
  simpa [product, coefficientMass_scalar] using
    coefficientMass_productFold ps (scalar u 1)

/-- Every physical coefficient, including those in a partially accumulated
product, is individually bounded by the L1 mass of the same list. -/
theorem storedCoefficient_le_mass (p : Poly) (e : Exponent) (c : Int)
    (h : (e,c) ∈ p) : c.natAbs ≤ coefficientMass p := by
  induction p with
  | nil => simp at h
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    simp only [List.mem_cons] at h
    rcases h with h | h
    · cases h
      simp [coefficientMass]
    · have hb := ih h
      simp only [coefficientMass]
      omega

/-- Any signed linear readout whose integer weights have magnitude at
most one is bounded by the same physical coefficient mass. -/
theorem observe_natAbs_le_mass (w : Exponent → Int) (p : Poly)
    (hw : ∀ e, (w e).natAbs ≤ 1) :
    (observe w p).natAbs ≤ coefficientMass p := by
  induction p with
  | nil => simp [observe, coefficientMass]
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    change (c*w e + observe w p).natAbs ≤ c.natAbs + coefficientMass p
    calc
      _ ≤ (c*w e).natAbs + (observe w p).natAbs := Int.natAbs_add_le _ _
      _ = c.natAbs * (w e).natAbs + (observe w p).natAbs := by rw [Int.natAbs_mul]
      _ ≤ c.natAbs * 1 + coefficientMass p :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (hw e)) ih
      _ = _ := by simp

theorem ownedSum_natAbs_le_mass (cap axis : Nat) (p : Poly) :
    (ownedSum cap axis p).natAbs ≤ coefficientMass p := by
  rw [ownedSum_observe]
  apply observe_natAbs_le_mass
  intro e
  split <;> decide

#print axioms observe_natAbs_le_mass
#print axioms ownedSum_natAbs_le_mass

-- Cancellation and sign fixtures use the actual representation.
example : coefficientMass (insertTerm [1] (-7) [([1],7)]) = 0 := by decide
example : coefficientMass (mul [([1],-3),([2],2)] [([0],-4)]) = 20 := by decide
example : coefficientMass (product 1 [[([0],1),([1],1)],[([0],1),([1],-1)]]) = 2 := by decide

#print axioms coefficientMass_insert
#print axioms coefficientMass_add
#print axioms coefficientMass_neg
#print axioms coefficientMass_scalar
#print axioms coefficientMass_mulRow
#print axioms coefficientMass_mulFold
#print axioms coefficientMass_mul
#print axioms coefficientMass_productFold
#print axioms coefficientMass_product
#print axioms storedCoefficient_le_mass

end GIR.Counting
