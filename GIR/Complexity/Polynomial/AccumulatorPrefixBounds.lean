import GIR.Complexity.Polynomial.ContractionCoefficientMass
import GIR.Complexity.Polynomial.ClusterCoefficientMass
import GIR.RobustRetrieval.RobustRetrievalPacket
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic

namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval

/-- A prefix of the actual addition fold cannot exceed the sum of the
absolute values of the entries already visited. The initial accumulator
is arbitrary, so this applies to intermediate as well as final states. -/
theorem signedFoldl_mass (xs : List α) (f : α → Int) (z : Int) (B : Nat)
    (h : ∀ x ∈ xs, (f x).natAbs ≤ B) :
    (xs.foldl (fun a x => a+f x) z).natAbs ≤ z.natAbs + xs.length*B := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    have hh := ih (z+f x) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hz := Int.natAbs_add_le z (f x)
    have hx := h x (by simp)
    simp only [List.foldl_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Prefix of an inner physical product row, using the native mass lemma
on the actual truncated list rather than a new multiplication routine. -/
theorem coefficientMass_take_le (p : Poly) (j : Nat) :
    coefficientMass (p.take j) ≤ coefficientMass p := by
  induction p generalizing j with
  | nil => simp [coefficientMass]
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    cases j with
    | zero => simp [coefficientMass]
    | succ j =>
      simp only [List.take_succ_cons,coefficientMass]
      exact Nat.add_le_add_left (ih j) _

theorem multiplication_row_prefix_mass (e : Exponent) (c : Int)
    (q acc : Poly) (j : Nat) :
    coefficientMass ((q.take j).foldl (fun a (f,v) =>
      insertTerm (List.zipWith (·+·) e f) (c*v) a) acc) ≤
      coefficientMass acc + c.natAbs*coefficientMass q :=
  (coefficientMass_mulRow e c (q.take j) acc).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (coefficientMass_take_le q j)) _)

theorem multiplication_prefix_mass (p q : Poly) (j : Nat) :
    coefficientMass ((p.take j).foldl (fun a (e,c) =>
      q.foldl (fun b (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) b) a) []) ≤
      coefficientMass p*coefficientMass q := by
  have h := coefficientMass_mulFold (p.take j) q []
  simp only [coefficientMass,Nat.zero_add] at h
  exact h.trans (Nat.mul_le_mul_right _ (coefficientMass_take_le p j))

#print axioms signedFoldl_mass
#print axioms coefficientMass_take_le
#print axioms multiplication_row_prefix_mass
#print axioms multiplication_prefix_mass
end GIR.Complexity
