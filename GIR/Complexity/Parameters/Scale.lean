import GIR.RobustRetrieval.AdviceBound

/-! A generic bounded resource selector. It searches only the logarithmic
input-size range, never a materialized geographic database. -/
namespace GIR.Complexity
open GIR.RobustRetrieval

/-- A candidate is admitted when its logarithmic resource budget consumes
at most half the available log-size. -/
def budgetStep (budget : Nat → Nat) (L best candidate : Nat) : Nat :=
  if 2*budget candidate ≤ L then max best candidate else best

/-- Largest admissible candidate in [0,L], with a minimum-scale fallback.
A linear scan of this logarithmic range avoids any monotonicity assumption
on future resource-budget implementations. -/
def selectBudget (budget : Nat → Nat) (L : Nat) : Nat :=
  (List.range (L+1)).foldl (budgetStep budget L) 3

private theorem budgetFold_spec (budget : Nat → Nat) (L : Nat) (xs : List Nat) (best : Nat) :
    best ≤ xs.foldl (budgetStep budget L) best ∧
    (∀ x ∈ xs, 2*budget x ≤ L → x ≤ xs.foldl (budgetStep budget L) best) ∧
    (xs.foldl (budgetStep budget L) best = best ∨
      (xs.foldl (budgetStep budget L) best ∈ xs ∧
        2*budget (xs.foldl (budgetStep budget L) best) ≤ L)) := by
  induction xs generalizing best with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    by_cases hx : 2*budget x ≤ L
    · rw [budgetStep, if_pos hx]
      obtain ⟨hbest,hall,hout⟩ := ih (max best x)
      refine ⟨(Nat.le_max_left _ _).trans hbest,?_,?_⟩
      · intro y hy hyb
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (Nat.le_max_right _ _).trans hbest
        · exact hall y hy hyb
      · rcases hout with he | ⟨hm,hb⟩
        · rcases Nat.le_total best x with h | h
          · right
            rw [he,Nat.max_eq_right h]
            exact ⟨by simp,hx⟩
          · left
            exact he.trans (Nat.max_eq_left h)
        · exact Or.inr ⟨List.mem_cons_of_mem _ hm,hb⟩
    · rw [budgetStep, if_neg hx]
      obtain ⟨hbest,hall,hout⟩ := ih best
      refine ⟨hbest,?_,?_⟩
      · intro y hy hyb
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (hx hyb).elim
        · exact hall y hy hyb
      · rcases hout with he | ⟨hm,hb⟩
        · exact Or.inl he
        · exact Or.inr ⟨List.mem_cons_of_mem _ hm,hb⟩

theorem selectBudget_ge (budget : Nat → Nat) (L : Nat) : 3 ≤ selectBudget budget L :=
  (budgetFold_spec budget L (List.range (L+1)) 3).1

theorem selectBudget_maximal (budget : Nat → Nat) (L s : Nat)
    (hs : s ≤ L) (hb : 2*budget s ≤ L) : s ≤ selectBudget budget L :=
  (budgetFold_spec budget L (List.range (L+1)) 3).2.1 s
    (List.mem_range.mpr (by omega)) hb

theorem selectBudget_le (budget : Nat → Nat) (L : Nat) :
    selectBudget budget L ≤ max 3 L := by
  rcases (budgetFold_spec budget L (List.range (L+1)) 3).2.2 with h | ⟨h,_⟩
  · change selectBudget budget L = 3 at h
    rw [h]
    exact Nat.le_max_left _ _
  · have hm := List.mem_range.mp h
    change selectBudget budget L < L+1 at hm
    exact (show selectBudget budget L ≤ L by omega).trans (Nat.le_max_right _ _)

theorem selectBudget_admissible (budget : Nat → Nat) (L : Nat)
    (hmin : 2*budget 3 ≤ L) : 2*budget (selectBudget budget L) ≤ L := by
  rcases (budgetFold_spec budget L (List.range (L+1)) 3).2.2 with h | ⟨_,h⟩
  · change selectBudget budget L = 3 at h
    rw [h]
    exact hmin
  · exact h

/-- Logarithmic upper envelope from the actual placement certificate:
slack(g,k) ≤ 17*g^(10*k). Using log2(g)+1 avoids computing g^k. -/
def placementSlackExponent (s : Nat) : Nat :=
  5+10*universalK (4*s^5)*((s^5).log2+1)

def scheduleScale (n : Nat) : Nat :=
  selectBudget placementSlackExponent (n+2).log2

theorem scheduleScale_ge (n : Nat) : 3 ≤ scheduleScale n :=
  selectBudget_ge _ _

theorem scheduleScale_le_log (n : Nat) : scheduleScale n ≤ max 3 (n+2).log2 :=
  selectBudget_le _ _

theorem scheduleScale_admissible (n : Nat)
    (h : 2*placementSlackExponent 3 ≤ (n+2).log2) :
    2*placementSlackExponent (scheduleScale n) ≤ (n+2).log2 :=
  selectBudget_admissible _ _ h

#print axioms selectBudget_maximal
#print axioms selectBudget_admissible
#print axioms scheduleScale_admissible
end GIR.Complexity
