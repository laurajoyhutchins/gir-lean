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

end GIR.Complexity.IndexedRecordTraversal
