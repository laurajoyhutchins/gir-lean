import GIR.Algebra.CoefficientAlgebra
import GIR.Foundations.ResourceFold

/-! Physical coefficient mass for GIR's actual sparse signed list.
This adapts the represented-product induction from the historical research
to exact signed integers. It counts every stored entry, even if input keys
are duplicated. Cancellation can only decrease the bound. -/
namespace GIR.Algebra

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

/-- Mass is additive over the actual stored list, without key uniqueness. -/
theorem coefficientMass_append (p q : Poly) :
    coefficientMass (p++q) = coefficientMass p + coefficientMass q := by
  induction p with
  | nil => simp [coefficientMass]
  | cons t p ih =>
    rcases t with ⟨e,z⟩
    simp [coefficientMass, ih, Nat.add_assoc]

theorem coefficientMass_take_le (p : Poly) (j : Nat) :
    coefficientMass (p.take j) ≤ coefficientMass p := by
  have h := coefficientMass_append (p.take j) (p.drop j)
  rw [List.take_append_drop] at h
  omega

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

/-- Every occurrence contributes its absolute coefficient once, at any
nonnegative scale. -/
theorem coefficientMass_scaledSum (q : Poly) (k : Nat) :
    (q.map fun t => k * t.2.natAbs).sum = k * coefficientMass q := by
  induction q with
  | nil => simp [coefficientMass]
  | cons t q ih =>
    rcases t with ⟨e,c⟩
    simp [coefficientMass, Nat.mul_add, ih]

/-- Shared bound for a fold whose step charges at most a scaled coefficient.
Applies to arbitrary accumulator types and to every shortened input list. -/
theorem coefficientMass_fold_charge (mass : A → Nat) (step : A → (Exponent × Int) → A)
    (q : Poly) (acc : A) (k : Nat)
    (hstep : ∀ a t, mass (step a t) ≤ mass a + k * t.2.natAbs) :
    mass (q.foldl step acc) ≤ mass acc + k * coefficientMass q := by
  have h := GIR.ResourceAlgebra.foldl_preserves GIR.ResourceAlgebra.natAdd
    q step (fun t => k * t.2.natAbs) (fun a n => mass a ≤ n)
    acc (mass acc) (Nat.le_refl _)
    (fun t _ a n ha => Nat.le_trans (hstep a t) (Nat.add_le_add_right ha _))
  change mass (q.foldl step acc) ≤ mass acc +
    GIR.ResourceAlgebra.natAdd.total (fun t => k * t.2.natAbs) q at h
  rwa [GIR.ResourceAlgebra.total_natAdd, coefficientMass_scaledSum] at h

theorem coefficientMass_add (p q : Poly) :
    coefficientMass (add p q) ≤ coefficientMass p + coefficientMass q := by
  have h := coefficientMass_fold_charge coefficientMass
    (fun acc t => insertTerm t.1 t.2 acc) q p 1 (by
      intro acc t
      simpa [Nat.add_comm] using coefficientMass_insert t.1 t.2 acc)
  simpa [add] using h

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

/-- One signed insertion law suffices for both native and projected products.
The result covers arbitrary row prefixes and arbitrary initial accumulators. -/
theorem coefficientMass_row_of_insert (ins : Exponent → Int → Poly → Poly)
    (hins : ∀ e z p, coefficientMass (ins e z p) ≤ z.natAbs + coefficientMass p)
    (e : Exponent) (c : Int) (q acc : Poly) :
    coefficientMass (q.foldl (fun a (f,v) =>
      ins (List.zipWith (·+·) e f) (c*v) a) acc) ≤
      coefficientMass acc + c.natAbs * coefficientMass q := by
  apply coefficientMass_fold_charge
  intro a t
  rcases t with ⟨f,v⟩
  simpa [Int.natAbs_mul, Nat.add_comm] using hins (List.zipWith (·+·) e f) (c*v) a

/-- Complete rows accumulate the same mass budget; no new nested induction. -/
theorem coefficientMass_rows_of_insert (ins : Exponent → Int → Poly → Poly)
    (hins : ∀ e z p, coefficientMass (ins e z p) ≤ z.natAbs + coefficientMass p)
    (p q acc : Poly) :
    coefficientMass (p.foldl (fun a (e,c) =>
      q.foldl (fun b (f,v) => ins (List.zipWith (·+·) e f) (c*v) b) a) acc) ≤
      coefficientMass acc + coefficientMass p * coefficientMass q := by
  have h := coefficientMass_fold_charge coefficientMass
    (fun a (e,c) => q.foldl (fun b (f,v) =>
      ins (List.zipWith (·+·) e f) (c*v) b) a) p acc (coefficientMass q) (by
      intro a t
      rcases t with ⟨e,c⟩
      simpa [Nat.mul_comm] using coefficientMass_row_of_insert ins hins e c q a)
  simpa [Nat.mul_comm] using h

/-- The actual product prefix has a common mass bound for every insertion
backend satisfying the same local signed-mass law. -/
theorem coefficientMass_partial_row_of_insert (ins : Exponent → Int → Poly → Poly)
    (hins : ∀ e z p, coefficientMass (ins e z p) ≤ z.natAbs + coefficientMass p)
    (p q rest : Poly) (e : Exponent) (z : Int) (j : Nat) :
    coefficientMass (productRow ins e z (q.take j) (productRows ins p q [])) ≤
      coefficientMass (p ++ (e,z)::rest)*coefficientMass q := by
  have hr := coefficientMass_row_of_insert ins hins e z (q.take j) (productRows ins p q [])
  have hm := coefficientMass_rows_of_insert ins hins p q []
  have ht := Nat.mul_le_mul_left z.natAbs (coefficientMass_take_le q j)
  change coefficientMass (productRow ins e z (q.take j) (productRows ins p q [])) ≤
    coefficientMass (productRows ins p q []) + z.natAbs*coefficientMass (q.take j) at hr
  change coefficientMass (productRows ins p q []) ≤
    coefficientMass [] + coefficientMass p*coefficientMass q at hm
  simp only [coefficientMass, Nat.zero_add] at hm
  rw [coefficientMass_append, coefficientMass, Nat.add_mul, Nat.add_mul]
  omega

theorem coefficientMass_mulRow (e : Exponent) (c : Int) (q acc : Poly) :
    coefficientMass (q.foldl (fun a (f,v) =>
      insertTerm (List.zipWith (·+·) e f) (c*v) a) acc) ≤
      coefficientMass acc + c.natAbs * coefficientMass q :=
  coefficientMass_row_of_insert insertTerm coefficientMass_insert e c q acc

theorem coefficientMass_mulFold (p q acc : Poly) :
    coefficientMass (p.foldl (fun a (e,c) =>
      q.foldl (fun b (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) b) a) acc) ≤
      coefficientMass acc + coefficientMass p * coefficientMass q :=
  coefficientMass_rows_of_insert insertTerm coefficientMass_insert p q acc

theorem coefficientMass_mul (p q : Poly) :
    coefficientMass (mul p q) ≤ coefficientMass p * coefficientMass q := by
  have h := coefficientMass_rows_of_insert insertTerm coefficientMass_insert p q []
  change coefficientMass (mul p q) ≤ coefficientMass [] + coefficientMass p * coefficientMass q at h
  exact (by simpa only [coefficientMass, Nat.zero_add] using h)

theorem coefficientMass_productFold (ps : List Poly) (acc : Poly) :
    coefficientMass (ps.foldl mul acc) ≤
      coefficientMass acc * (ps.map coefficientMass).prod := by
  have h := GIR.ResourceAlgebra.foldl_preserves GIR.ResourceAlgebra.natMul
    ps mul coefficientMass (fun p n => coefficientMass p ≤ n)
    acc (coefficientMass acc) (Nat.le_refl _)
    (fun p _ a n ha => Nat.le_trans (coefficientMass_mul a p) (Nat.mul_le_mul_right _ ha))
  change coefficientMass (ps.foldl mul acc) ≤ coefficientMass acc *
    GIR.ResourceAlgebra.natMul.total coefficientMass ps at h
  rwa [GIR.ResourceAlgebra.total_natMul] at h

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

#print axioms coefficientMass_fold_charge
#print axioms coefficientMass_rows_of_insert
#print axioms coefficientMass_partial_row_of_insert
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

end GIR.Algebra
