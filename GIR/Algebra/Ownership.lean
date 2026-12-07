import GIR.Algebra.Polynomial

/-! First qualifying coordinate semantics of the executable owner. -/
namespace GIR.Counting

/-- Exact first eligible coordinate, retaining the original list index. -/
def firstLow (cap : Nat) : Exponent → Nat → Option Nat
  | [],_ => none
  | d::ds,j => if d ≤ cap then some j else firstLow cap ds (j+1)

private theorem firstLow_zip (cap : Nat) (e : Exponent) (j : Nat) :
    ((e.zipIdx j).find? (fun (d,_) => d ≤ cap)).map Prod.snd =
      firstLow cap e j := by
  induction e generalizing j with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : d ≤ cap <;> simp [List.zipIdx_cons,firstLow,hd,ih]

theorem owner_firstLow (cap : Nat) (e : Exponent) :
    owner cap e = firstLow cap e 0 := firstLow_zip cap e 0

theorem firstLow_none (cap : Nat) (e : Exponent) (j : Nat) :
    firstLow cap e j = none ↔ ∀ d ∈ e, cap < d := by
  induction e generalizing j with
  | nil => simp [firstLow]
  | cons d ds ih =>
    by_cases hd : d ≤ cap <;> simp [firstLow,hd,ih] <;> omega

theorem firstLow_some (cap : Nat) (e : Exponent) (j a : Nat)
    (h : firstLow cap e j = some a) :
    j ≤ a ∧ a-j < e.length ∧ e[a-j]! ≤ cap ∧
      ∀ i < a-j, cap < e[i]! := by
  induction e generalizing j a with
  | nil => simp [firstLow] at h
  | cons d ds ih =>
    by_cases hd : d ≤ cap
    · have he : j = a := by simpa [firstLow,hd] using h
      subst a
      simp [hd]
    · have h' : firstLow cap ds (j+1) = some a := by simpa [firstLow,hd] using h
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

theorem owner_some_spec (cap : Nat) (e : Exponent) (a : Nat)
    (h : owner cap e = some a) :
    a < e.length ∧ e[a]! ≤ cap ∧ ∀ i < a, cap < e[i]! := by
  rw [owner_firstLow] at h
  simpa using (firstLow_some cap e 0 a h).2

/-- Existence and uniqueness of the least eligible coordinate under the budget. -/
theorem owner_unique_least (cap : Nat) (e : Exponent)
    (hpos : 0 < e.length) (hdeg : e.sum ≤ e.length * cap) :
    ∃ a, owner cap e = some a ∧ a < e.length ∧ e[a]! ≤ cap ∧
      ∀ i, i < e.length → e[i]! ≤ cap → a ≤ i := by
  obtain ⟨a,ha,hlen,hcap⟩ := owner_exists cap e hpos hdeg
  refine ⟨a,ha,hlen,hcap,?_⟩
  intro i _ hi
  have hm := (owner_some_spec cap e a ha).2.2
  apply Nat.le_of_not_gt
  intro h
  exact (Nat.not_lt_of_ge hi) (hm i h)

#print axioms owner_firstLow
#print axioms firstLow_none
#print axioms firstLow_some
#print axioms owner_some_spec
#print axioms owner_unique_least

end GIR.Counting
