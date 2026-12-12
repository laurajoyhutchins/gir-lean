import Lean
import Mathlib.Data.Nat.Basic

namespace GIR.Complexity.ProducerControl
/-- A finite, ordered walk of any deterministic guarded cursor. The
same constructors, concatenation and elimination rule serve both DFS
controllers; their different traversal orders are proved separately. -/
inductive FiniteCursorWalk {α : Sort*} (step : α → α) (running : α → Bool) :
    Nat → α → α → Prop
  | nil (c) : FiniteCursorWalk step running 0 c c
  | cons {n c d} : running c = true → FiniteCursorWalk step running n (step c) d →
      FiniteCursorWalk step running (n+1) c d

theorem FiniteCursorWalk.trans {α : Sort*} {step : α → α} {running : α → Bool}
    {n m : Nat} {a b c : α}
    (h : FiniteCursorWalk step running n a b)
    (k : FiniteCursorWalk step running m b c) :
    FiniteCursorWalk step running (n+m) a c := by
  induction h with
  | nil => simpa using k
  | @cons n a b hg ht ih =>
    simpa only [Nat.succ_add] using FiniteCursorWalk.cons hg (ih k)

theorem FiniteCursorWalk.inductFrom {α : Sort*} {step : α → α} {running : α → Bool}
    {n : Nat} {a b : α} (h : FiniteCursorWalk step running n a b)
    (P : Nat → α → Prop) (h0 : P 0 b)
    (hs : ∀ k c, running c = true → P k (step c) → P (k+1) c) : P n a := by
  induction h with
  | nil => exact h0
  | cons hg _ ih => exact hs _ _ hg (ih h0)


end GIR.Complexity.ProducerControl
