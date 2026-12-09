import GIR.Complexity.Representation.BinomialWord

/-! Arithmetic boundary for composing the recovered measured multiplier,
new division command and recovered measured adder. No machine call or
input preparation is asserted by this numerical lemma. -/
namespace GIR.Complexity.BinomialStepBoundary
open GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

theorem decode_eq (xs : List Bool) : decodeCoord xs = toNat xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [decodeCoord,bitVal,ih]

theorem sum_next (n j : Nat) :
    (statsRun n (j+1)).2 = (statsRun n j).2+(statsRun n (j+1)).1 := by
  simp only [statsRun_correct]
  rfl

/-- The product may be the actual unnormalized word returned by the
multiplier; exact division does not require canonical padding. -/
theorem product_division (n j : Nat) (word : List Bool)
    (h : toNat word = (statsRun n j).1*(n-j)) :
    let den := List.replicate (j+1) ()
    let out := SmallDivisor.divideWord den word
    toNat out.1 = (statsRun n (j+1)).1 ∧ out.2 = [] ∧
    out.1.length = word.length := by
  dsimp only
  let den := List.replicate (j+1) ()
  have hd : 0 < den.length := by simp [den]
  have hv := SmallDivisor.binomial_division n j den word (by simp [den])
    (by rw [decode_eq]; exact h)
  have hs := SmallDivisor.divide_spec den word hd
  dsimp only at hs
  rw [← SmallDivisor.divide_projection] at hv
  rw [← SmallDivisor.divide_projection]
  exact ⟨by rw [← decode_eq]; exact hv.1,hv.2,hs.2.2.1⟩

/-- Normalize actual quotient and sum words to the existing binomial
state invariant. This separates arithmetic correctness from port layout. -/
theorem normalize_step (n j : Nat) (q s : List Bool)
    (hq : toNat q = (statsRun n (j+1)).1)
    (hs : toNat s = (statsRun n j).2+toNat q) :
    BinomialWord.valid n (j+1) ⟨trimBits q,trimBits s⟩ := by
  have hsum : toNat s = (statsRun n (j+1)).2 := by rw [hs,hq,sum_next]
  have hqbound := (statsRun_bounds n (j+1)).1
  have hsbound := (statsRun_bounds n (j+1)).2
  have hp := Nat.two_pow_pos n
  refine ⟨(trimBits_spec q).1.trans hq,(trimBits_spec s).1.trans hsum,?_,?_⟩
  · apply trimmed_width_of_bound
    rw [hq,Nat.pow_succ]
    omega
  · apply trimmed_width_of_bound
    rw [hsum,Nat.pow_succ]
    omega

/-- Conservative budget for the linked multiply/transfer/divide/add
stages, excluding normalization and counter/input construction. -/
def stepBound (W : Nat) : Nat :=
  100*(2*W+1)^2 + (3*(2*W+1)+3) +
    ((2*W+1)*(19*W+17)+3) + 100*(3*W+2)^2

theorem stepBound_quadratic (W : Nat) : stepBound W ≤ 2000*(W+1)^2 := by
  have h2 : 2*W+1 ≤ 2*(W+1) := by omega
  have h3 : 3*W+2 ≤ 3*(W+1) := by omega
  have hm := Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left h2 2)
  have ha := Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left h3 2)
  have hd := Nat.mul_le_mul h2 (show 19*W+17 ≤ 19*(W+1) by omega)
  have hx : W+1 ≤ (W+1)^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hy : 1 ≤ (W+1)^2 := Nat.pow_pos (by omega)
  have hmul : 100*(2*(W+1))^2 = 400*(W+1)^2 := by rw [Nat.mul_pow]; omega
  have hadd : 100*(3*(W+1))^2 = 900*(W+1)^2 := by rw [Nat.mul_pow]; omega
  have hdiv : 2*(W+1)*(19*(W+1)) = 38*(W+1)^2 := by rw [Nat.pow_succ,Nat.pow_one]; calc
    _ = (2*19)*((W+1)*(W+1)) := by ac_rfl
    _ = _ := rfl
  rw [hmul] at hm
  rw [hadd] at ha
  rw [hdiv] at hd
  unfold stepBound
  omega

#print axioms decode_eq
#print axioms sum_next
#print axioms product_division
#print axioms normalize_step
#print axioms stepBound_quadratic
end GIR.Complexity.BinomialStepBoundary
