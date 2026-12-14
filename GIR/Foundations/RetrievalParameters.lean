import Lean

/-! Shared exact numerical retrieval width and bounded minimization of
the sufficient packet inequality, independent of retrieval proofs. -/
namespace GIR.RobustRetrieval

def widthForDoublings (q t : Nat) : Nat := q*(q*t)

/-- A proved feasible endpoint, not the chosen width. -/
def doublingLimit (q : Nat) : Nat := 14+7*(q.log2+1)

def packetPrefactor (q t : Nat) : Nat :=
  let k := widthForDoublings q t
  q*(q+1)*(2*k+1)

theorem doublingLimit_le (q : Nat) : doublingLimit q ≤ 32*(q.log2+1) := by
  unfold doublingLimit
  omega

theorem doublingLimit_admissible (q : Nat) (hq : 0 < q) :
    packetPrefactor q (doublingLimit q) ≤ 2^(doublingLimit q+1) := by
  let a := q.log2+1
  let k := widthForDoublings q (doublingLimit q)
  have ha : 0 < a := by dsimp [a]; omega
  have hq2 : q ≤ 2^a := Nat.le_of_lt ((Nat.log2_lt (by omega : q ≠ 0)).mp (by dsimp [a]; omega))
  have ha2 : a ≤ 2^a := Nat.le_of_lt Nat.lt_two_pow_self
  have hk : k ≤ 64*q*q*a := by
    calc
      k ≤ widthForDoublings q (32*a) :=
        Nat.mul_le_mul_left q (Nat.mul_le_mul_left q (doublingLimit_le q))
      _ ≤ _ := by
        unfold widthForDoublings
        have hh : q*(q*(32*a)) = 32*q*q*a := by
          grind [Nat.mul_assoc,Nat.mul_comm]
        rw [hh]
        exact Nat.mul_le_mul_right a (Nat.mul_le_mul_right q
          (Nat.mul_le_mul_right q (by decide : 32 ≤ 64)))
  have hkp : 0 < k := by
    unfold k widthForDoublings doublingLimit
    exact Nat.mul_pos hq (Nat.mul_pos hq (by omega))
  have hwidth : (2*k+1) ≤ 3*k := by omega
  have hk2 : k ≤ 2^(6+3*a) := by
    calc
      k ≤ 64*q*q*a := hk
      _ ≤ 64*(2^a)*(2^a)*(2^a) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) hq2) hq2) ha2
      _ = 2^(6+3*a) := by
        have he : 6+3*a = 6+a+a+a := by omega
        rw [he, Nat.pow_add 2 (6+a+a) a, Nat.pow_add 2 (6+a) a, Nat.pow_add 2 6 a]
  have hcoarse : q*k*(2*k+1) ≤ 2^(14+7*a) := by
    calc
      q*k*(2*k+1) ≤ q*k*(3*k) := Nat.mul_le_mul_left _ hwidth
      _ ≤ 2^a * 2^(6+3*a) * (3*2^(6+3*a)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hq2 hk2) (Nat.mul_le_mul_left 3 hk2)
      _ ≤ 2^a * 2^(6+3*a) * (4*2^(6+3*a)) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul_right _ (by decide)
      _ = 2^(14+7*a) := by
        have he : 14+7*a = a+(6+3*a)+(2+(6+3*a)) := by omega
        rw [he, Nat.pow_add 2 (a+(6+3*a)) (2+(6+3*a)),
          Nat.pow_add 2 a (6+3*a), Nat.pow_add 2 2 (6+3*a)]
  have hqk : q ≤ k := by
    unfold k widthForDoublings
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hq (by unfold doublingLimit; omega))
  change q*(q+1)*(2*k+1) ≤ 2^(14+7*a+1)
  calc
    _ ≤ q*(2*k)*(2*k+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2*(q*k*(2*k+1)) := by ac_rfl
    _ ≤ 2*2^(14+7*a) := Nat.mul_le_mul_left 2 hcoarse
    _ = 2^(14+7*a+1) := by rw [Nat.pow_succ,Nat.mul_comm]


/-- Check the sufficient inequality without constructing the power of two.
The scaled geometric prefactor P must be at most 2^(t+1).
Equivalently log₂(P-1) < t+1, including P=0 and P=1. -/
def doublingFits (q t : Nat) : Prop :=
  (packetPrefactor q t-1).log2 < t+1

instance (q t : Nat) : Decidable (doublingFits q t) :=
  inferInstanceAs (Decidable ((packetPrefactor q t-1).log2 < t+1))

theorem doublingFits_iff (q t : Nat) (ht : 0 < t) :
    doublingFits q t ↔ packetPrefactor q t ≤ 2^(t+1) := by
  unfold doublingFits
  by_cases h : packetPrefactor q t-1 = 0
  · rw [h]
    simp only [Nat.log2_zero]
    have hp := Nat.two_pow_pos (t+1)
    omega
  · rw [Nat.log2_lt h]
    omega

def doublingStep (q best i : Nat) : Nat :=
  if doublingFits q (i+1) then min best (i+1) else best

/-- Search only up to the logarithmic certified endpoint. -/
def retrievalDoublings (q : Nat) : Nat :=
  (List.range (doublingLimit q)).foldl (doublingStep q) (doublingLimit q)

theorem doublingFold_bounds (q : Nat) (xs : List Nat) (best : Nat) (hb : 0 < best) :
    0 < xs.foldl (doublingStep q) best ∧ xs.foldl (doublingStep q) best ≤ best := by
  induction xs generalizing best with
  | nil => exact ⟨hb,Nat.le_refl _⟩
  | cons x xs ih =>
    rw [List.foldl_cons]
    have hs : 0 < doublingStep q best x ∧ doublingStep q best x ≤ best := by
      unfold doublingStep
      split
      · refine ⟨?_,Nat.min_le_left _ _⟩
        rcases Nat.le_total best (x+1) with h | h
        · rw [Nat.min_eq_left h]
          exact hb
        · rw [Nat.min_eq_right h]
          omega
      · exact ⟨hb,Nat.le_refl _⟩
    obtain ⟨hp,hle⟩ := ih (doublingStep q best x) hs.1
    exact ⟨hp,Nat.le_trans hle hs.2⟩

theorem doublingFold_fits (q : Nat) (xs : List Nat) (best : Nat)
    (hb : doublingFits q best) : doublingFits q (xs.foldl (doublingStep q) best) := by
  induction xs generalizing best with
  | nil => exact hb
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    unfold doublingStep
    split
    · rename_i hx
      rcases Nat.le_total best (x+1) with h | h
      · simpa only [Nat.min_eq_left h] using hb
      · simpa only [Nat.min_eq_right h] using hx
    · exact hb

theorem doublingFold_minimal (q : Nat) (xs : List Nat) (best : Nat) (hb : 0 < best)
    (i : Nat) (hi : i ∈ xs) (hf : doublingFits q (i+1)) :
    xs.foldl (doublingStep q) best ≤ i+1 := by
  induction xs generalizing best with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.foldl_cons]
    have hs : 0 < doublingStep q best x := by
      unfold doublingStep
      split
      · rcases Nat.le_total best (x+1) with h | h
        · rw [Nat.min_eq_left h]; exact hb
        · rw [Nat.min_eq_right h]; omega
      · exact hb
    rcases List.mem_cons.mp hi with rfl | hi
    · have h := (doublingFold_bounds q xs (doublingStep q best i) hs).2
      exact Nat.le_trans h (by unfold doublingStep; rw [if_pos hf]; exact Nat.min_le_right _ _)
    · exact ih (doublingStep q best x) hs hi

theorem retrievalDoublings_pos (q : Nat) : 0 < retrievalDoublings q :=
  (doublingFold_bounds q (List.range (doublingLimit q)) (doublingLimit q)
    (by unfold doublingLimit; omega)).1

theorem retrievalDoublings_le_limit (q : Nat) : retrievalDoublings q ≤ doublingLimit q :=
  (doublingFold_bounds q (List.range (doublingLimit q)) (doublingLimit q)
    (by unfold doublingLimit; omega)).2

theorem retrievalDoublings_le (q : Nat) :
    retrievalDoublings q ≤ 32*(q.log2+1) :=
  Nat.le_trans (retrievalDoublings_le_limit q) (doublingLimit_le q)

theorem retrievalDoublings_admissible (q : Nat) (hq : 0 < q) :
    packetPrefactor q (retrievalDoublings q) ≤ 2^(retrievalDoublings q+1) := by
  apply (doublingFits_iff _ _ (retrievalDoublings_pos q)).1
  apply doublingFold_fits
  exact (doublingFits_iff _ _ (by unfold doublingLimit; omega)).2
    (doublingLimit_admissible q hq)

/-- Global minimum of the sufficient inequality over positive t,
including candidates beyond the finite search limit. -/
theorem retrievalDoublings_minimal (q t : Nat) (ht : 0 < t)
    (hf : packetPrefactor q t ≤ 2^(t+1)) : retrievalDoublings q ≤ t := by
  by_cases h : doublingLimit q ≤ t
  · exact Nat.le_trans (retrievalDoublings_le_limit q) h
  · have hm : t-1 ∈ List.range (doublingLimit q) := List.mem_range.mpr (by omega)
    have he : t-1+1 = t := by omega
    have hfit := (doublingFits_iff q t ht).2 hf
    have hfit' : doublingFits q (t-1+1) := by rw [he]; exact hfit
    have hmin := doublingFold_minimal q _ (doublingLimit q)
      (by unfold doublingLimit; omega) (t-1) hm hfit'
    simpa only [retrievalDoublings,he] using hmin

def universalK (q : Nat) : Nat := widthForDoublings q (retrievalDoublings q)

theorem universalK_pos (q : Nat) (hq : 0 < q) : 0 < universalK q := by
  unfold universalK widthForDoublings
  exact Nat.mul_pos hq (Nat.mul_pos hq (retrievalDoublings_pos q))

#print axioms retrievalDoublings_admissible
#print axioms retrievalDoublings_minimal
end GIR.RobustRetrieval
