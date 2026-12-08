import Lean

namespace GIR.Complexity.DFSResourceArithmetic

/-- A bound on the four structural workspace terms, independent of the leaf. -/
theorem outerSpace_le (B n clauses thresholdLength A : Nat) :
    let X := B + n + 3 * clauses + thresholdLength + 3
    let P := 1 + (2 * B + 2) * (clauses * 3 + 2)
    (n + 1 + P + 11 * B + 13) +
      ((A + 24) * (B + thresholdLength + 1)^4) +
      (P + (n + 1) + 620001 * (4 * B + 3)^2) + 100 * (n + 1) ≤
      (100000000 + A) * X^4 := by
  dsimp only
  let X := B + n + 3 * clauses + thresholdLength + 3
  let P := 1 + (2 * B + 2) * (clauses * 3 + 2)
  have hx : 0 < X := by dsimp [X]; omega
  have hb : B ≤ X := by dsimp [X]; omega
  have hn : n + 1 ≤ X := by dsimp [X]; omega
  have hc : clauses * 3 + 2 ≤ X := by dsimp [X]; omega
  have ht : B + thresholdLength + 1 ≤ X := by dsimp [X]; omega
  have hlin : 2 * B + 2 ≤ 2 * X := by dsimp [X]; omega
  have hfront : P ≤ 1 + 2 * X^2 := by
    calc
      P ≤ 1 + (2 * X) * X := Nat.add_le_add_left (Nat.mul_le_mul hlin hc) 1
      _ = _ := by simp [Nat.pow_succ, Nat.mul_assoc]
  have hsquare : (4 * B + 3)^2 ≤ 49 * X^2 := by
    calc
      _ ≤ (7 * X)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by rw [Nat.mul_pow]
  have hsel := Nat.mul_le_mul_left (A + 24) (Nat.pow_le_pow_left ht 4)
  have h1 : X ≤ X^4 := by
    simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 4)
  have h2 : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  have h4 : 1 ≤ X^4 := Nat.one_le_pow _ _ hx
  have hbranch := Nat.mul_le_mul_left 620001 hsquare
  change (n + 1 + P + 11 * B + 13) + ((A + 24) * (B + thresholdLength + 1)^4) +
    (P + (n + 1) + 620001 * (4 * B + 3)^2) + 100 * (n + 1) ≤ (100000000 + A) * X^4
  simp only [Nat.add_mul] at hsel ⊢
  omega

/-- The arithmetic part of one measured visit includes all cleanup work. -/
theorem visitTime_le (B n clauses thresholdLength A leafTime bound : Nat) :
    let X := B + n + 3 * clauses + thresholdLength + 3
    9 * B + 11 +
      (A * (B + thresholdLength + 1)^4 + 1 +
        (max (621000 * (4 * B + 3)^2) (leafTime + 100 * (n + 1)) + 1 +
          ((2 * bound + 3) * 257 + 1))) + 1 ≤
      (100000000 + A) * X^4 + leafTime + 514 * bound := by
  dsimp only
  let X := B + n + 3 * clauses + thresholdLength + 3
  have hx : 0 < X := by dsimp [X]; omega
  have hb : B ≤ X := by dsimp [X]; omega
  have hn : n + 1 ≤ X := by dsimp [X]; omega
  have ht : B + thresholdLength + 1 ≤ X := by dsimp [X]; omega
  have hsquare : (4 * B + 3)^2 ≤ 49 * X^2 := by
    calc
      _ ≤ (7 * X)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by rw [Nat.mul_pow]
  have hsel := Nat.mul_le_mul_left A (Nat.pow_le_pow_left ht 4)
  have hbranch := Nat.mul_le_mul_left 621000 hsquare
  have hmax : max (621000 * (4 * B + 3)^2) (leafTime + 100 * (n + 1)) ≤
      621000 * (4 * B + 3)^2 + (leafTime + 100 * (n + 1)) := by omega
  have h1 : X ≤ X^4 := by simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 4)
  have h2 : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  have h4 : 1 ≤ X^4 := Nat.one_le_pow _ _ hx
  change 9 * B + 11 + (A * (B + thresholdLength + 1)^4 + 1 +
    (max (621000 * (4 * B + 3)^2) (leafTime + 100 * (n + 1)) + 1 +
      ((2 * bound + 3) * 257 + 1))) + 1 ≤ (100000000 + A) * X^4 + leafTime + 514 * bound
  simp only [Nat.add_mul] at ⊢
  omega

#print axioms outerSpace_le
#print axioms visitTime_le
end GIR.Complexity.DFSResourceArithmetic
