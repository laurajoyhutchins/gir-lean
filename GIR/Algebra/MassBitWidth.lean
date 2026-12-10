import GIR.Algebra.OwnershipMassEnvelope

namespace GIR.Algebra

/-- A strict binary width for a natural, including zero. -/
def strictWidth (n : Nat) : Nat := n.log2+1

theorem strictWidth_sound (n : Nat) : n < 2^strictWidth n := by
  by_cases h : n = 0
  · simp [h,strictWidth]
  · exact (Nat.log2_lt h).mp (by simp [strictWidth])

private theorem pow2_add_lt (x y b d : Nat) (hx : x < 2^b) (hy : y < 2^d) :
    x+y < 2^(max b d+1) := by
  have hxb := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_max_left b d))
  have hyb := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (Nat.le_max_right b d))
  rw [Nat.pow_succ]
  omega

/-- Binary-width arithmetic avoids evaluating the positive mass itself.
The sum rule uses one carry bit; product widths add. -/
def massWidthAlgebra : MarkedAlgebra Nat :=
  ⟨1,fun _ z => strictWidth (max 1 z.natAbs),
    fun _ z n => max (strictWidth z.natAbs) n+1,
    fun b d => max b d+1,id,Nat.add⟩

theorem positiveMass_width_interpretation :
    Interpretation positiveMassAlgebra massWidthAlgebra (fun m b => m < 2^b) := by
  constructor
  · decide
  · intro w z; exact strictWidth_sound _
  · intro e z m b h
    exact pow2_add_lt _ _ _ _ (strictWidth_sound _) h
  · intro m b n d hm hn
    exact pow2_add_lt _ _ _ _ hm hn
  · intro m b h; exact h
  · intro m b n d hm hn
    change m*n < 2^(b+d)
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le hm (Nat.le_of_lt hn) (Nat.pow_pos (by decide))

#print axioms positiveMass_width_interpretation
end GIR.Algebra
