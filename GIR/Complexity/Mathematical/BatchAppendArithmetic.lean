import Lean

namespace GIR.Complexity.Mathematical.BatchAppendArithmetic

/-- Each charged append is bounded by twenty times its payload length plus
one record. The final order restoration is bounded by ten times the
encoded stream length. No physical payload generation is charged here. -/
theorem append_sum_le {α : Type} (bs : List α) (size cost : α → Nat)
    (h : ∀ b ∈ bs, cost b ≤ 20*(size b+1)) :
    (bs.map cost).sum ≤ 20*((bs.map size).sum+bs.length) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem append_reverse_le (a s n r : Nat)
    (ha : a ≤ 20*(s+n)) (hr : r ≤ 10*(1+2*s+2*n)) :
    a+r ≤ 20*(1+2*s+2*n) := by omega

#print axioms append_sum_le
#print axioms append_reverse_le
end GIR.Complexity.Mathematical.BatchAppendArithmetic
