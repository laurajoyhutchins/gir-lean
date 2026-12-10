import GIR.Complexity.Polynomial.PolyTPolynomial
import ToTuring.Lib.Unary

/-! Pairwise polynomial multiplication is polynomial in the encoded
operand sizes. This says nothing about an unbounded sequence of products:
that needs the existing GIR intermediate-support and coefficient bounds. -/
namespace GIR.Complexity.PolyTMultiplication
open Groundwork GIR.Algebra PolyTPolynomial

set_option maxHeartbeats 4000000 in
/-- Indexing only a list-length bounded range avoids any iteration
over the numeric magnitude of a binary input. -/
theorem exponentAdd_poly :
    PolyT (fun p : Exponent × Exponent => List.zipWith (·+·) p.1 p.2) := by
  have hn : Unary (fun p : Exponent × Exponent =>
      min p.1.length p.2.length) :=
    Unary.of_le (Unary.of_length (w := fun p : Exponent × Exponent => p.1) (by fun_prop))
      (by fun_prop) (fun p => Nat.min_le_left _ _)
  have hr : PolyT (fun p : Exponent × Exponent => List.range (min p.1.length p.2.length)) := PolyT.range hn
  have hm : PolyT (fun q : (Exponent × Exponent) × Nat =>
      q.1.1.getD q.2 0 + q.1.2.getD q.2 0) := by fun_prop
  refine (PolyT.map (f := fun (p : Exponent × Exponent) (i : Nat) =>
    p.1.getD i 0 + p.2.getD i 0) hm hr).congr fun p => ?_
  apply List.ext_getElem
  · simp [List.length_zipWith]
  · intro i hi hj
    have hmin : i < min p.1.length p.2.length := by
      simpa using hi
    have hleft : i < p.1.length := lt_of_lt_of_le hmin (Nat.min_le_left _ _)
    have hright : i < p.2.length := lt_of_lt_of_le hmin (Nat.min_le_right _ _)
    simp [List.getElem_zipWith, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hleft, List.getElem?_eq_getElem hright]

def pairTerm (p : Term × Term) : Term :=
  (List.zipWith (·+·) p.1.1 p.2.1, p.1.2*p.2.2)

theorem pairTerm_poly : PolyT pairTerm := by
  have he : PolyT (fun p : Term × Term =>
      List.zipWith (·+·) p.1.1 p.2.1) :=
    PolyT.comp (g := fun p : Term × Term => (p.1.1,p.2.1))
      exponentAdd_poly (by fun_prop)
  exact PolyT.prodMk he (by fun_prop)

def pairTerms (p q : Poly) : Poly :=
  (p.product q).map pairTerm

theorem pairTerms_poly : PolyT (fun p : Poly × Poly => pairTerms p.1 p.2) := by
  have hp : PolyT (fun p : Poly × Poly => p.1.product p.2) :=
    PolyT.product (by fun_prop) (by fun_prop)
  exact PolyT.map (f := fun (_ : Poly × Poly) t => pairTerm t)
    (PolyT.comp (g := fun p : (Poly × Poly) × (Term × Term) => p.2)
      pairTerm_poly (by fun_prop)) hp

/-- This is exactly the existing nested traversal, including order and
all duplicate and cancelling contributions. No commutativity assumption. -/
theorem mul_eq_pairTerms (p q : Poly) :
    mul p q = GIR.Algebra.add [] (pairTerms p q) := by
  unfold mul
  have h (a : Poly) :
      productRows insertTerm p q a = GIR.Algebra.add a (pairTerms p q) := by
    induction p generalizing a with
    | nil => rfl
    | cons t ts ih =>
      change productRows insertTerm ts q (productRow insertTerm t.1 t.2 q a) = _
      rw [ih (productRow insertTerm t.1 t.2 q a)]
      unfold pairTerms
      rw [show (t::ts).product q = q.map (Prod.mk t) ++ ts.product q by rfl]
      simp only [List.map_append, GIR.Algebra.add, List.foldl_append,
        List.foldl_map, Function.comp_def, productRow, productStep, pairTerm]
      rfl
  exact h []

/-- Compose the polynomial-size pair list and the certified addition.
The intermediate list has at most |p|*|q| terms; no new recursion in
machine code is introduced. -/
theorem mul_poly : PolyT (fun p : Poly × Poly => mul p.1 p.2) :=
  (PolyT.comp (g := fun p : Poly × Poly => (([] : Poly),pairTerms p.1 p.2))
    add_poly (PolyT.prodMk (PolyT.const []) pairTerms_poly)).congr
      (fun p => (mul_eq_pairTerms _ _).symm)

#print axioms exponentAdd_poly
#print axioms pairTerm_poly
#print axioms pairTerms_poly
#print axioms mul_eq_pairTerms
#print axioms mul_poly
end GIR.Complexity.PolyTMultiplication
