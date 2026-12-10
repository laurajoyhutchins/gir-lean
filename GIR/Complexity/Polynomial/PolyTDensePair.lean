import GIR.Algebra.DensePairUpdate
import GIR.Algebra.BoundedCoefficients
import GIRSignedFold
import ToTuring.Lib.List3
import ToTuring.Lib.Unary

/-! Compile the actual dense pair update by the recovered PolyT
closure library. The destination is already supplied at this boundary;
numeric target generation and the outer traversal are not certified
by this theorem. No register or stack placement is specified here. -/
namespace GIR.Complexity.PolyTDensePair
open Groundwork GIR.Algebra.DensePairUpdate

abbrev Input := Option Nat × Int × Int × List Int

theorem update_poly :
    PolyT (fun p : Input => applyPair p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hlist : PolyT (fun p : Input => p.2.2.2) := by fun_prop
  have hr : PolyT (fun p : Input => List.range p.2.2.2.length) :=
    PolyT.range (Unary.of_length hlist)
  have hbody : PolyT (fun q : Input × Nat =>
    if q.1.1 = some q.2 then
      q.1.2.2.2.getD q.2 0 + q.1.2.1*q.1.2.2.1
    else q.1.2.2.2.getD q.2 0) := by
    fun_prop
  exact (PolyT.map hbody hr).congr fun p =>
    (applyPair_eq_map p.1 p.2.1 p.2.2.1 p.2.2.2).symm

/-- The right coefficient lookup belongs to the same operation, rather
than an uncharged host callback. The caller retains its left coefficient
throughout the row. -/
abbrev RowInput := Option Nat × Int × Nat × List Int × List Int

theorem row_update_poly : PolyT (fun p : RowInput =>
    applyPair p.1 p.2.1 (p.2.2.2.1.getD p.2.2.1 0) p.2.2.2.2) := by
  exact PolyT.comp
    (g := fun p : RowInput => (p.1,p.2.1,p.2.2.2.1.getD p.2.2.1 0,p.2.2.2.2))
    update_poly (by fun_prop)

open GIR.Algebra.OwnershipQuotient

/-- The existing mixed-radix target at the least significant digit.
An overweight current coordinate discards the contribution. -/
theorem cellProduct_zero (c i j : Nat) :
    cellProduct c 0 i j = if i+j ≤ c then some (i+j) else none := by
  by_cases h : i+j ≤ c <;> simp [cellProduct, decode, combine, project, index, h]

/-- Numeric recurrence for the existing target, not a new ownership
rule. Earlier coordinates saturate; only the current digit truncates. -/
theorem cellProduct_succ (c a i j : Nat) :
    cellProduct c (a+1) i j =
      (cellProduct c a (i % cells c a) (j % cells c a)).map
        (fun k => min (c+1) (i / cells c a + j / cells c a) * cells c a + k) := by
  unfold cellProduct
  simp only [decode, combine, List.zipWith_cons_cons, project]
  cases project c a
      (List.zipWith (·+·) (decode c a (i % cells c a)) (decode c a (j % cells c a))) <;>
    simp [index]

/-- The radix weight is binary output, computed with the imported
power theorem. Only the axis count needs a unary bound; the cap does not. -/
theorem cells_poly {α : Type} [Enc α] {c a : α → Nat}
    (hc : PolyT c) (ha : Unary a) :
    PolyT (fun x => cells (c x) (a x)) := by
  have hb : PolyT (fun x => c x+2) := by fun_prop
  have hp := PolyT.pow_unary hb ha
  have ht : PolyT (fun x => (c x+1)*(c x+2)^(a x)) :=
    PolyT.mul (by fun_prop) hp
  exact ht.congr fun x => (cells_formula (c x) (a x)).symm

/-- All arithmetic in a successor digit is compiler-supplied. The
radix weight and recursively obtained suffix index are explicit typed
values, not a host target oracle. -/
theorem target_digit_poly :
    PolyT (fun p : Nat × Nat × Nat × Nat × Nat =>
      min (p.1+1) (p.2.2.1 / p.2.1 + p.2.2.2.1 / p.2.1) * p.2.1 + p.2.2.2.2) := by
  let T := Nat × Nat × Nat × Nat × Nat
  have hc : PolyT (fun p : T => p.1+1) := by fun_prop
  have hi : PolyT (fun p : T => p.2.2.1 / p.2.1) := by fun_prop
  have hj : PolyT (fun p : T => p.2.2.2.1 / p.2.1) := by fun_prop
  have hw : PolyT (fun p : T => p.2.1) := by fun_prop
  have hk : PolyT (fun p : T => p.2.2.2.2) := by fun_prop
  exact PolyT.add (PolyT.mul (PolyT.min' hc (PolyT.add hi hj)) hw) hk

theorem target_remainder_poly :
    PolyT (fun p : Nat × Nat × Nat =>
      (p.2.1 % p.1, p.2.2 % p.1)) := by
  fun_prop

example : cellProduct 2 1 9 1 = some 10 := by decide
example : cellProduct 2 1 10 2 = none := by decide

#print axioms update_poly
#print axioms row_update_poly
#print axioms cellProduct_zero
#print axioms cellProduct_succ
#print axioms cells_poly
#print axioms target_digit_poly
#print axioms target_remainder_poly
end GIR.Complexity.PolyTDensePair
