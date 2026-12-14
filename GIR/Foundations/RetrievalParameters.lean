import Lean
import Mathlib.Tactic.Ring

/-! Shared exact numerical retrieval width and bounded minimization of
the sufficient packet inequality, independent of retrieval proofs. -/
namespace GIR.RobustRetrieval

def widthForGap (q m : Nat) : Nat := q*m

/-- A proved feasible endpoint, not the chosen width. -/
def doublingLimit (q : Nat) : Nat := 14+7*(q.log2+1)

def packetPrefactor (q m : Nat) : Nat :=
  let k := widthForGap q m
  q*(q+1)*(2*k+1)

theorem doublingLimit_le (q : Nat) : doublingLimit q ≤ 32*(q.log2+1) := by
  unfold doublingLimit
  omega

theorem doublingLimit_admissible (q : Nat) (hq : 0 < q) :
    packetPrefactor q (q*doublingLimit q) ≤ 2^(doublingLimit q+1) := by
  let a := q.log2+1
  let k := widthForGap q (q*doublingLimit q)
  have ha : 0 < a := by dsimp [a]; omega
  have hq2 : q ≤ 2^a := Nat.le_of_lt ((Nat.log2_lt (by omega : q ≠ 0)).mp (by dsimp [a]; omega))
  have ha2 : a ≤ 2^a := Nat.le_of_lt Nat.lt_two_pow_self
  have hk : k ≤ 64*q*q*a := by
    calc
      k ≤ widthForGap q (q*(32*a)) :=
        Nat.mul_le_mul_left q (Nat.mul_le_mul_left q (doublingLimit_le q))
      _ ≤ _ := by
        unfold widthForGap
        have hh : q*(q*(32*a)) = 32*q*q*a := by
          grind [Nat.mul_assoc,Nat.mul_comm]
        rw [hh]
        exact Nat.mul_le_mul_right a (Nat.mul_le_mul_right q
          (Nat.mul_le_mul_right q (by decide : 32 ≤ 64)))
  have hkp : 0 < k := by
    unfold k widthForGap doublingLimit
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
    unfold k widthForGap
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hq (by unfold doublingLimit; omega))
  change q*(q+1)*(2*k+1) ≤ 2^(14+7*a+1)
  calc
    _ ≤ q*(2*k)*(2*k+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2*(q*k*(2*k+1)) := by ac_rfl
    _ ≤ 2*2^(14+7*a) := Nat.mul_le_mul_left 2 hcoarse
    _ = 2^(14+7*a+1) := by rw [Nat.pow_succ,Nat.mul_comm]


/-- The second-order Bernoulli bound supplies fourfold growth in q
paired steps. The proof is entirely over natural numbers. -/
theorem paired_block_polynomial (q r : Nat) :
    q^2*(q+2)^(r+1) ≥
      (q^2+2*q*(r+1)+2*r*(r+1))*q^(r+1) := by
  induction r with
  | zero =>
    exact le_of_eq (by ring)
  | succ r ih =>
    let A := q^2+2*q*(r+1)+2*r*(r+1)
    let B := q^2+2*q*(r+1+1)+2*(r+1)*(r+1+1)
    have h : q*B ≤ (q+2)*A := by
      have he : (q+2)*A = q*B+4*r*(r+1) := by dsimp [A,B]; ring
      rw [he]
      exact Nat.le_add_right _ _
    change B*q^(r+1+1) ≤ q^2*(q+2)^(r+1+1)
    calc
      _ = (q*B)*q^(r+1) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((q+2)*A)*q^(r+1) := Nat.mul_le_mul_right _ h
      _ = (q+2)*(A*q^(r+1)) := by ac_rfl
      _ ≤ (q+2)*(q^2*(q+2)^(r+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem paired_block_growth (q : Nat) (hq : 2 ≤ q) :
    4*q^q ≤ (q+2)^q := by
  obtain ⟨r,hr⟩ : ∃ r : Nat, q = r+1 := ⟨q-1,by omega⟩
  have hp := paired_block_polynomial q r
  have hA : 4*q^2 ≤ q^2+2*q*(r+1)+2*r*(r+1) := by
    have hqr : q ≤ 2*r := by omega
    have hm := Nat.mul_le_mul_right q hqr
    calc
      4*q^2 = (q^2+2*q*q)+q*q := by ring
      _ ≤ (q^2+2*q*q)+(2*r)*q := Nat.add_le_add_left hm _
      _ = _ := by rw [← hr]
  have hp' : q^2*(4*q^q) ≤ q^2*(q+2)^q := by
    calc
      _ = (4*q^2)*q^q := by ac_rfl
      _ ≤ (q^2+2*q*(r+1)+2*r*(r+1))*q^q := Nat.mul_le_mul_right _ hA
      _ ≤ _ := by simpa only [← hr] using hp
  exact Nat.le_of_mul_le_mul_left hp' (Nat.pow_pos (by omega : 0 < q))

/-- Numeric search endpoint, not a prescribed retrieval width. -/
def gapLimit (q : Nat) : Nat := max 1 (q*doublingLimit q)

def gapFits (q m : Nat) : Prop :=
  (packetPrefactor q m)^2*q^m ≤ 4*(q+2)^m

instance (q m : Nat) : Decidable (gapFits q m) :=
  inferInstanceAs (Decidable ((packetPrefactor q m)^2*q^m ≤ 4*(q+2)^m))

theorem gapLimit_pos (q : Nat) : 0 < gapLimit q :=
  Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _)

theorem gapLimit_eq (q : Nat) (hq : 0 < q) :
    gapLimit q = q*doublingLimit q := by
  have h : 0 < q*doublingLimit q :=
    Nat.mul_pos hq (by unfold doublingLimit; omega)
  exact Nat.max_eq_right (by omega)

theorem gapLimit_fits (q : Nat) : gapFits q (gapLimit q) := by
  by_cases hq : 2 ≤ q
  · have hq0 : 0 < q := by omega
    rw [gapLimit_eq q hq0]
    let T := doublingLimit q
    have hp := doublingLimit_admissible q hq0
    have hg : 4^T*q^(q*T) ≤ (q+2)^(q*T) := by
      rw [Nat.pow_mul q q T,Nat.pow_mul (q+2) q T,← Nat.mul_pow]
      exact Nat.pow_le_pow_left (paired_block_growth q hq) T
    change (packetPrefactor q (q*T))^2*q^(q*T) ≤ 4*(q+2)^(q*T)
    calc
      _ ≤ (2^(T+1))^2*q^(q*T) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp 2)
      _ = 4*(4^T*q^(q*T)) := by
        have hpow : (2^T)^2 = 4^T := by
          calc
            _ = (2^T)*(2^T) := by rw [Nat.pow_two]
            _ = (2*2)^T := by rw [Nat.mul_pow]
            _ = 4^T := rfl
        have he : (2^(T+1))^2 = 4*4^T := by
          rw [Nat.pow_succ,Nat.mul_pow,hpow]
          ring
        rw [he]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hg
  · have he : q = 0 ∨ q = 1 := by omega
    rcases he with rfl | rfl <;> decide

/-- A clamped candidate keeps the step polynomial even for arbitrary
binary input indices. The clamp is inactive on the actual scan. -/
def gapCandidate (q i : Nat) : Nat := min (gapLimit q) (i+1)

theorem gapCandidate_pos (q i : Nat) : 0 < gapCandidate q i := by
  unfold gapCandidate
  rcases Nat.le_total (gapLimit q) (i+1) with h | h
  · rw [Nat.min_eq_left h]; exact gapLimit_pos q
  · rw [Nat.min_eq_right h]; omega

theorem gapCandidate_eq (q i : Nat) (hi : i < gapLimit q) :
    gapCandidate q i = i+1 :=
  Nat.min_eq_right (by omega)

def gapStep (q best i : Nat) : Nat :=
  if gapFits q (gapCandidate q i) then min best (gapCandidate q i) else best

/-- Minimum positive gap satisfying the direct squared ratio certificate. -/
def retrievalGap (q : Nat) : Nat :=
  (List.range (gapLimit q)).foldl (gapStep q) (gapLimit q)

theorem gapStep_bounds (q best i : Nat) (hb : 0 < best) :
    0 < gapStep q best i ∧ gapStep q best i ≤ best := by
  unfold gapStep
  split
  · refine ⟨?_,Nat.min_le_left _ _⟩
    rcases Nat.le_total best (gapCandidate q i) with h | h
    · rw [Nat.min_eq_left h]; exact hb
    · rw [Nat.min_eq_right h]; exact gapCandidate_pos q i
  · exact ⟨hb,Nat.le_refl _⟩

theorem gapFold_bounds (q : Nat) (xs : List Nat) (best : Nat) (hb : 0 < best) :
    0 < xs.foldl (gapStep q) best ∧ xs.foldl (gapStep q) best ≤ best := by
  induction xs generalizing best with
  | nil => exact ⟨hb,Nat.le_refl _⟩
  | cons x xs ih =>
    rw [List.foldl_cons]
    have hs := gapStep_bounds q best x hb
    obtain ⟨hp,hle⟩ := ih (gapStep q best x) hs.1
    exact ⟨hp,Nat.le_trans hle hs.2⟩

theorem gapFold_fits (q : Nat) (xs : List Nat) (best : Nat)
    (hb : gapFits q best) : gapFits q (xs.foldl (gapStep q) best) := by
  induction xs generalizing best with
  | nil => exact hb
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    unfold gapStep
    split
    · rename_i hx
      rcases Nat.le_total best (gapCandidate q x) with h | h
      · simpa only [Nat.min_eq_left h] using hb
      · simpa only [Nat.min_eq_right h] using hx
    · exact hb

theorem gapFold_minimal (q : Nat) (xs : List Nat) (best : Nat) (hb : 0 < best)
    (i : Nat) (hi : i ∈ xs) (hf : gapFits q (gapCandidate q i)) :
    xs.foldl (gapStep q) best ≤ gapCandidate q i := by
  induction xs generalizing best with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.foldl_cons]
    have hs := gapStep_bounds q best x hb
    rcases List.mem_cons.mp hi with rfl | hi
    · have h := (gapFold_bounds q xs (gapStep q best i) hs.1).2
      have hs' : gapStep q best i ≤ gapCandidate q i := by
        simp [gapStep,hf,Nat.min_le_right]
      exact Nat.le_trans h hs'
    · exact ih (gapStep q best x) hs.1 hi

theorem retrievalGap_pos (q : Nat) : 0 < retrievalGap q :=
  (gapFold_bounds q (List.range (gapLimit q)) (gapLimit q) (gapLimit_pos q)).1

theorem retrievalGap_le_limit (q : Nat) : retrievalGap q ≤ gapLimit q :=
  (gapFold_bounds q (List.range (gapLimit q)) (gapLimit q) (gapLimit_pos q)).2

theorem retrievalGap_admissible (q : Nat) : gapFits q (retrievalGap q) :=
  gapFold_fits q _ _ (gapLimit_fits q)

/-- Global minimum over all positive gaps, including those beyond the
finite scan. -/
theorem retrievalGap_minimal (q m : Nat) (hm : 0 < m)
    (hf : gapFits q m) : retrievalGap q ≤ m := by
  by_cases h : gapLimit q ≤ m
  · exact Nat.le_trans (retrievalGap_le_limit q) h
  · have hi : m-1 < gapLimit q := by omega
    have he : gapCandidate q (m-1) = m := by
      rw [gapCandidate_eq q _ hi]; omega
    have hfit : gapFits q (gapCandidate q (m-1)) := by rw [he]; exact hf
    have hh := gapFold_minimal q (List.range (gapLimit q)) (gapLimit q)
      (gapLimit_pos q) (m-1) (List.mem_range.mpr hi) hfit
    rw [he] at hh
    exact hh

/-- For a fixed gap, the prefactor increases with q while the ratio
(q+2)/q decreases. Cross multiplication avoids rational arithmetic. -/
theorem gapFits_of_le (a b m : Nat) (ha : 0 < a) (hab : a ≤ b)
    (h : gapFits b m) : gapFits a m := by
  have hb : 0 < b := by omega
  have hp : packetPrefactor a m ≤ packetPrefactor b m := by
    unfold packetPrefactor widthForGap
    exact Nat.mul_le_mul (Nat.mul_le_mul hab (Nat.add_le_add_right hab 1))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m hab)) 1)
  have hr : (b+2)*a ≤ (a+2)*b := by
    calc
      _ = a*b+2*a := by ring
      _ ≤ a*b+2*b := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hab) _
      _ = _ := by ring
  have hrp := Nat.pow_le_pow_left hr m
  rw [Nat.mul_pow,Nat.mul_pow] at hrp
  unfold gapFits at h ⊢
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb : 0 < b^m)
  calc
    _ = ((packetPrefactor a m)^2*b^m)*a^m := by ac_rfl
    _ ≤ ((packetPrefactor b m)^2*b^m)*a^m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp 2))
    _ ≤ (4*(b+2)^m)*a^m := Nat.mul_le_mul_right _ h
    _ = 4*((b+2)^m*a^m) := by ac_rfl
    _ ≤ 4*((a+2)^m*b^m) := Nat.mul_le_mul_left _ hrp
    _ = _ := by ac_rfl

def universalK (q : Nat) : Nat := widthForGap q (retrievalGap q)

theorem universalK_pos (q : Nat) (hq : 0 < q) : 0 < universalK q :=
  Nat.mul_pos hq (retrievalGap_pos q)

theorem universalK_le_limit (q : Nat) :
    universalK q ≤ q*(q*(32*(q.log2+1))) := by
  by_cases hq : q = 0
  · simp [hq,universalK,widthForGap]
  · unfold universalK widthForGap
    apply Nat.mul_le_mul_left
    exact (retrievalGap_le_limit q).trans
      (by rw [gapLimit_eq q (by omega)]; exact Nat.mul_le_mul_left _ (doublingLimit_le q))

#print axioms retrievalGap_admissible
#print axioms retrievalGap_minimal
#print axioms gapFits_of_le
end GIR.RobustRetrieval
