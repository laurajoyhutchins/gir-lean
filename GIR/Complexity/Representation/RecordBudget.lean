import Mathlib.Data.List.Basic

namespace GIR.Complexity.IndexedRecordTraversal

/-- One allowance per physical record: six instructions per payload bit,
the callback allowance, and seven framing and guard instructions. -/
def budget (payload : α → List Bool) (cost : α → Nat) (entries : List α) : Nat :=
  (entries.map (fun e => 6*(payload e).length+cost e+7)).sum

@[simp] theorem budget_nil (payload : α → List Bool) (cost : α → Nat) :
    budget payload cost [] = 0 := rfl

@[simp] theorem budget_cons (payload : α → List Bool) (cost : α → Nat) (e : α) (es : List α) :
    budget payload cost (e::es) =
      6*(payload e).length+cost e+7+budget payload cost es := rfl

/-- Maximum local physical-body allowance, independent of the number
of visits. The final guard is accounted for separately by the loop. -/
def peakVisit (payload : α → List Bool) (cost : α → Nat) (entries : List α) : Nat :=
  (entries.map (fun e => 6*(payload e).length+cost e+6)).foldr max 0

theorem visit_le_peakVisit (payload : α → List Bool) (cost : α → Nat)
    (entries : List α) (e : α) (he : e ∈ entries) :
    6*(payload e).length+cost e+6 ≤ peakVisit payload cost entries := by
  induction entries with
  | nil => simp at he
  | cons x xs ih =>
    simp only [List.mem_cons] at he
    change _ ≤ max (6*(payload x).length+cost x+6) (peakVisit payload cost xs)
    rcases he with rfl | he
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih he) (Nat.le_max_right _ _)

end GIR.Complexity.IndexedRecordTraversal
