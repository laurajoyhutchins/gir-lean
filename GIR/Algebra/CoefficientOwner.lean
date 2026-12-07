import GIR.Algebra.Polynomial

/-! First qualifying coordinate semantics of the executable owner. -/
namespace GIR.Counting

/-- Exact first eligible coordinate, retaining the original list index. -/
def firstEligibleAxisFrom (cap : Nat) : Exponent → Nat → Option Nat
  | [],_ => none
  | d::ds,j => if d ≤ cap then some j else firstEligibleAxisFrom cap ds (j+1)

private theorem firstLow_zip (cap : Nat) (e : Exponent) (j : Nat) :
    ((e.zipIdx j).find? (fun (d,_) => d ≤ cap)).map Prod.snd =
      firstEligibleAxisFrom cap e j := by
  induction e generalizing j with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : d ≤ cap <;> simp [List.zipIdx_cons,firstEligibleAxisFrom,hd,ih]

theorem owner_eq_firstEligibleAxisFrom (cap : Nat) (e : Exponent) :
    owner cap e = firstEligibleAxisFrom cap e 0 := firstLow_zip cap e 0

theorem firstEligibleAxisFrom_eq_none_iff (cap : Nat) (e : Exponent) (j : Nat) :
    firstEligibleAxisFrom cap e j = none ↔ ∀ d ∈ e, cap < d := by
  induction e generalizing j with
  | nil => simp [firstEligibleAxisFrom]
  | cons d ds ih =>
    by_cases hd : d ≤ cap <;> simp [firstEligibleAxisFrom,hd,ih] <;> omega

theorem firstEligibleAxisFrom_eq_some_bounds (cap : Nat) (e : Exponent) (j a : Nat)
    (h : firstEligibleAxisFrom cap e j = some a) :
    j ≤ a ∧ a-j < e.length ∧ e[a-j]! ≤ cap ∧
      ∀ i < a-j, cap < e[i]! := by
  induction e generalizing j a with
  | nil => simp [firstEligibleAxisFrom] at h
  | cons d ds ih =>
    by_cases hd : d ≤ cap
    · have he : j = a := by simpa [firstEligibleAxisFrom,hd] using h
      subst a
      simp [hd]
    · have h' : firstEligibleAxisFrom cap ds (j+1) = some a := by simpa [firstEligibleAxisFrom,hd] using h
      obtain ⟨hj,hlen,hdeg,hmin⟩ := ih (j+1) a h'
      have he : a-j = (a-(j+1))+1 := by omega
      refine ⟨by omega,by simp [he]; omega,?_,?_⟩
      · simpa [he] using hdeg
      · intro i hi
        cases i with
        | zero => simpa using (Nat.lt_of_not_ge hd)
        | succ i =>
          have hi' : i < a-(j+1) := by omega
          simpa using hmin i hi'

theorem owner_eq_some_implies_firstEligible (cap : Nat) (e : Exponent) (a : Nat)
    (h : owner cap e = some a) :
    a < e.length ∧ e[a]! ≤ cap ∧ ∀ i < a, cap < e[i]! := by
  rw [owner_eq_firstEligibleAxisFrom] at h
  simpa using (firstEligibleAxisFrom_eq_some_bounds cap e 0 a h).2

/-- Existence and uniqueness of the least eligible coordinate under the budget. -/
theorem owner_exists_leastEligible_of_totalDegree_le (cap : Nat) (e : Exponent)
    (hpos : 0 < e.length) (hdeg : e.sum ≤ e.length * cap) :
    ∃ a, owner cap e = some a ∧ a < e.length ∧ e[a]! ≤ cap ∧
      ∀ i, i < e.length → e[i]! ≤ cap → a ≤ i := by
  obtain ⟨a,ha,hlen,hcap⟩ := owner_exists_of_totalDegree_le cap e hpos hdeg
  refine ⟨a,ha,hlen,hcap,?_⟩
  intro i _ hi
  have hm := (owner_eq_some_implies_firstEligible cap e a ha).2.2
  apply Nat.le_of_not_gt
  intro h
  exact (Nat.not_lt_of_ge hi) (hm i h)

#print axioms owner_eq_firstEligibleAxisFrom
#print axioms firstEligibleAxisFrom_eq_none_iff
#print axioms firstEligibleAxisFrom_eq_some_bounds
#print axioms owner_eq_some_implies_firstEligible
#print axioms owner_exists_leastEligible_of_totalDegree_le


/-! Compatibility names for active dependent milestones. Use canonical names in new proofs. -/
abbrev firstLow := @firstEligibleAxisFrom
abbrev owner_firstLow := @owner_eq_firstEligibleAxisFrom
abbrev firstLow_none := @firstEligibleAxisFrom_eq_none_iff
abbrev firstLow_some := @firstEligibleAxisFrom_eq_some_bounds
abbrev owner_some_spec := @owner_eq_some_implies_firstEligible
abbrev owner_unique_least := @owner_exists_leastEligible_of_totalDegree_le

end GIR.Counting
