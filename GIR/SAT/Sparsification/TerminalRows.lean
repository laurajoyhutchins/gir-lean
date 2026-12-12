import Lean.Elab.Tactic.Omega

namespace GIR.SAT.Sparsification

private theorem nonempty_rows_le_occurrences {α : Type} (rows : List (List α))
    (h : [] ∉ rows) : rows.length ≤ rows.flatten.length := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have hrest : [] ∉ rest := fun hm => h (List.mem_cons_of_mem _ hm)
    have hr := ih hrest
    cases row with
    | nil => exact False.elim (h (by simp))
    | cons a tail => simp only [List.flatten_cons, List.length_append,List.length_cons]; omega

/-- A normalized list of clauses can contain at most one empty clause.
All other clauses consume at least one literal occurrence. -/
theorem terminal_rows_le_occurrences {α : Type} (rows : List (List α))
    (h : rows.Nodup) : rows.length ≤ rows.flatten.length+1 := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have h' := List.nodup_cons.mp h
    cases row with
    | nil =>
      have hr := nonempty_rows_le_occurrences rest h'.1
      simpa using Nat.add_le_add_right hr 1
    | cons a tail =>
      have hr := ih h'.2
      simp only [List.flatten_cons,List.length_append,List.length_cons]
      omega

#print axioms terminal_rows_le_occurrences
end GIR.SAT.Sparsification
