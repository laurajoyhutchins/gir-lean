import Lean

namespace GIR.Complexity.Mathematical

/-- Count the global advice recursion, the axis loop, each split-advice
recursion, and each mask recursion. Per-node data manipulation is not
charged here. The factors count invocations, including the leaves. -/
def prefixVisits (D J w V : Nat) : Nat :=
  J + D*w + D*w*J + D*w*D*V

/-- Internal enumeration nodes are covered by the same batch multiplicity
as the paper's leaf estimate, with a linear prefix-length overhead. -/
theorem prefixVisits_le (D J w V K d e : Nat)
    (hD : 1 ≤ D) (hw : 1 ≤ w) (hK : 1 ≤ K)
    (hJ : J ≤ (d+1)*D) (hV : V ≤ (e+1)*K) :
    prefixVisits D J w V ≤ (2*(d+1)+e+2)*(D^2*K*w) := by
  let B := D^2*K*w
  have hD2 : D ≤ D*D := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left D hD
  have hDw : D*w ≤ B := by
    calc
      _ ≤ (D*D)*w := Nat.mul_le_mul_right w hD2
      _ ≤ (D*D)*K*w := Nat.mul_le_mul_right w (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (D*D) hK)
      _ = B := by unfold B; rw [Nat.pow_two]
  have hB : D ≤ B := by
    apply Nat.le_trans _ hDw
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left D hw
  have hglob : J ≤ (d+1)*B := Nat.le_trans hJ (Nat.mul_le_mul_left _ hB)
  have hsplit : D*w*J ≤ (d+1)*B := by
    calc
      _ ≤ D*w*((d+1)*D) := Nat.mul_le_mul_left _ hJ
      _ = (d+1)*(D*D*w) := by ac_rfl
      _ ≤ (d+1)*B := by
        apply Nat.mul_le_mul_left
        unfold B
        rw [Nat.pow_two]
        exact Nat.mul_le_mul_right w (by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left (D*D) hK)
  have hmask : D*w*D*V ≤ (e+1)*B := by
    calc
      _ ≤ D*w*D*((e+1)*K) := Nat.mul_le_mul_left _ hV
      _ = (e+1)*B := by unfold B; rw [Nat.pow_two]; ac_rfl
  unfold prefixVisits
  calc
    _ ≤ (d+1)*B+B+(d+1)*B+(e+1)*B :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hglob hDw) hsplit) hmask
    _ = (2*(d+1)+e+2)*B := by
      simp only [Nat.add_mul,Nat.two_mul,Nat.one_mul]
      omega

#print axioms prefixVisits_le
end GIR.Complexity.Mathematical
