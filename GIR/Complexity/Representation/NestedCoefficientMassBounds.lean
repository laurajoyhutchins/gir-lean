import GIR.Complexity.Representation.NestedSignedTotals
import GIR.Complexity.Enumeration.EnumerationAccounting
import GIR.Algebra.PolynomialMass

/-! Identify the two-bucket fold's physical mass and callback counts with
GIR's established resource definitions. No Mathlib or machine-cost premise. -/
namespace GIR.Complexity
open GIR.Counting GIR.RobustRetrieval

theorem physicalMass_eq_coefficientMass (p : Poly) :
    physicalMass p = coefficientMass p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    simpa [physicalMass, coefficientMass] using congrArg (c.natAbs + ·) ih

theorem maskVisits_eq_maskLeafCount (n cap : Nat) :
    maskVisits n cap = maskLeafCount n cap := by
  simpa [maskVisits] using foldMasks_count n cap [] 0

private theorem foldl_inc (xs : List α) (z : Nat) :
    xs.foldl (fun a _ => a+1) z = z+xs.length := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_comm, Nat.add_left_comm]

theorem adviceVectors_length_prod (ds : List (List Int)) :
    (adviceVectors ds).length = (ds.map List.length).prod := by
  have h := foldChoices_count ds [] 0
  rw [foldChoices_from_empty, foldl_inc] at h
  simpa using h

/-- The established coefficient mass and callback count, not a second
resource model. This bound remains conditional on the physical product
bound for the actual enumerated contractions. -/
theorem countSchemeTotals_mass (s : Scheme I H) (cap C : Nat)
    (h : ∀ eta ∈ adviceVectors s.domains, ∀ gamma ∈ adviceVectors s.domains,
      ∀ axis < s.width, ∀ mask,
        coefficientMass (contractPoly s (s.unpack eta) (s.unpack gamma) axis mask) ≤ C) :
    totalMass (countSchemeTotals s cap) ≤
      ((s.domains.map List.length).prod)^2 * maskLeafCount s.incidences.length cap * s.width * C := by
  have hh := countSchemeTotalsFrom_mass s cap C ⟨0,0⟩ (by
    intro eta he gamma hg axis ha mask
    rw [physicalMass_eq_coefficientMass]
    exact h eta he gamma hg axis ha mask)
  rw [adviceVectors_length_prod, maskVisits_eq_maskLeafCount] at hh
  simpa [countSchemeTotals, totalMass, Nat.pow_two, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] using hh

/-- Factorwise exponential bounds turn the physical mass product into an
additive bit-width exponent, without taking the log of a possibly zero
callback count. -/
theorem product_exponent (D V A C d v a c : Nat)
    (hD : D ≤ 2^d) (hV : V ≤ 2^v) (hA : A ≤ 2^a) (hC : C ≤ 2^c) :
    D^2*V*A*C ≤ 2^(2*d+v+a+c) := by
  calc
    _ ≤ (2^d)^2 * 2^v * 2^a * 2^c :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) hV) hA) hC
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, Nat.mul_comm d 2]

theorem countSchemeTotals_exponent (s : Scheme I H) (cap C d v a c : Nat)
    (h : ∀ eta ∈ adviceVectors s.domains, ∀ gamma ∈ adviceVectors s.domains,
      ∀ axis < s.width, ∀ mask,
        coefficientMass (contractPoly s (s.unpack eta) (s.unpack gamma) axis mask) ≤ C)
    (hD : (s.domains.map List.length).prod ≤ 2^d)
    (hV : maskLeafCount s.incidences.length cap ≤ 2^v)
    (hA : s.width ≤ 2^a) (hC : C ≤ 2^c) :
    totalMass (countSchemeTotals s cap) ≤ 2^(2*d+v+a+c) :=
  Nat.le_trans (countSchemeTotals_mass s cap C h) (product_exponent _ _ _ _ _ _ _ _ hD hV hA hC)

example : product 1 [[([0],7),([1],-7)]] = [([0],7),([1],-7)] := by decide
example : physicalMass [([0],7),([1],-7)] = 14 := by decide
example : maskVisits 5 2 = 16 := by decide
example : (adviceVectors [[1,2],[]]).length = 0 := by decide

#print axioms physicalMass_eq_coefficientMass
#print axioms maskVisits_eq_maskLeafCount
#print axioms adviceVectors_length_prod
#print axioms countSchemeTotals_mass
#print axioms product_exponent
#print axioms countSchemeTotals_exponent
end GIR.Complexity
