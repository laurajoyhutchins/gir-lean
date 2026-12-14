import Mathlib.Data.Fin.Basic

/-! Finite numerical resource folds over explicit ordinal indices. -/
set_option autoImplicit false

namespace GIR.Complexity.FiniteResources

/-- Sum the numbered cells, with no `Fintype` or `Finset` instance. -/
def sum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + sum n (fun i => f i.succ)

/-- Maximum over a numbered table, with zero for the empty table. -/
def maximum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => max (f 0) (maximum n (fun i => f i.succ))

theorem sum_le {n B : Nat} (f : Fin n → Nat) (h : ∀ i, f i ≤ B) :
    sum n f ≤ n*B := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))) (by rw [Nat.add_comm]; exact Nat.le_refl _)

theorem le_maximum {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ maximum n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih (fun j => f j.succ) j) (Nat.le_max_right _ _)

theorem le_sum {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ sum n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih (fun j => f j.succ) j) (Nat.le_add_left _ _)

end GIR.Complexity.FiniteResources
