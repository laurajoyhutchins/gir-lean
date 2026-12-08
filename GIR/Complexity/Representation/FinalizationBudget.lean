import Lean

/-! Numeric bookkeeping for the existing subtraction, normalization and
multiplicity routines. The cost premises refer to their separate actual
trace theorems; this module does not postulate a machine execution. -/
namespace GIR.Complexity.Representation.FinalizationBudget

/-- Saturating subtraction is faithful to signed accumulation only under
nonnegativity. Do not treat an underflow as a certified zero count. -/
theorem signed_difference (p q : Nat) (h : q ≤ p) :
    ((p-q : Nat) : Int) = (p : Int) - (q : Int) := by omega

theorem restored_signed (p q u : Nat) (h : q ≤ p) :
    ((2^u*(p-q) : Nat) : Int) = (2^u : Nat) * ((p : Int) - (q : Int)) := by
  simp [Int.natCast_mul, signed_difference p q h]

/-- Subtraction preserves the operand words and returns a word of length
at most their combined length. Normalization is charged on that word. -/
theorem finalizer_budget (L W u sub norm shift : Nat)
    (hw : W ≤ L) (hs : sub ≤ 100*(L+1))
    (hn : norm ≤ 17*W+29) (hh : shift ≤ 6*u+8) :
    sub+norm+shift+1 ≤ 117*L+6*u+138 := by omega

/-- Including unary cancellation, the used and unused budgets share the
same ambient variable count. The additional one is the outer halt. -/
theorem with_header_budget (L W n m u sub norm cancel shift : Nat)
    (hpartition : m+u=n) (hw : W ≤ L) (hs : sub ≤ 100*(L+1))
    (hn : norm ≤ 17*W+29) (hc : cancel ≤ 6*m+6)
    (hh : shift ≤ 6*u+8) :
    sub+norm+cancel+shift+1 ≤ 117*L+6*n+144 := by omega

example : ((2^3*(9-4) : Nat) : Int) = 40 := by decide
example : ((2^4*(7-7) : Nat) : Int) = 0 := by decide
example : ((2^3*(4-9) : Nat) : Int) ≠ (8 : Int)*(4-9) := by decide

#print axioms signed_difference
#print axioms restored_signed
#print axioms finalizer_budget
#print axioms with_header_budget
end GIR.Complexity.Representation.FinalizationBudget
