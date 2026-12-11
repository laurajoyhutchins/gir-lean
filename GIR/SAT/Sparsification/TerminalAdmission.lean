import GIR.SAT.Sparsification.TerminalRows
import GIR.SAT.OccurrenceBounds
import GIR.Complexity.Parameters.Scale

namespace GIR.SAT.Sparsification
open GIR.SAT.Occurrence GIR.Complexity

/-- The actual occurrence-copy reduction of a normalized terminal has at
most two clauses per copy, plus the possible empty clause. -/
theorem terminal_reduced_rows (n : Nat) (f : GIR.CNF.Formula) (h : f.Nodup) :
    (reduce n f).formula.length ≤ 2*(reduce n f).n+1 := by
  have h₁ := terminal_rows_le_occurrences f h
  have h₂ := reduce_clause_count_le n f
  rw [reduce_variable_count]
  omega

/-- A quadratic sparsification threshold fits the fourth-power schedule
used for the geographic terminal resource theorem. -/
theorem scheduled_terminal_dimensions (C M n : Nat) (f : GIR.CNF.Formula)
    (hn : f.Nodup) (hM : M ≤ C*(scheduleScale n)^2)
    (hd : (reduce n f).n ≤ 4*M^2*n) :
    (reduce n f).n ≤ (4*C^2)*(scheduleScale n)^4*n ∧
    (reduce n f).formula.length ≤ 2*(reduce n f).n+1 := by
  refine ⟨Nat.le_trans hd ?_, terminal_reduced_rows n f hn⟩
  calc
    4*M^2*n ≤ 4*(C*(scheduleScale n)^2)^2*n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM 2))
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul,show 2*2=4 by decide]; ac_rfl

#print axioms terminal_reduced_rows
#print axioms scheduled_terminal_dimensions
end GIR.SAT.Sparsification
