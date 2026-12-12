import Lean.Elab.Tactic.Omega

namespace GIR.Complexity

/-- Fixed polynomial postprocessing preserves a polynomial times a
sublinear exponential envelope. The polynomial acts on the charged
numerical dimension, not its bit length. -/
theorem polynomial_envelope (K d c m h E : Nat)
    (hE : E ≤ K * (m+2)^d * 2^h) :
    c*(E+1)^c ≤ c*(K+1)^c*(m+2)^(d*c)*2^(c*h) := by
  let A := (m+2)^d * 2^h
  have hA : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  have hb : E+1 ≤ (K+1)*A := by
    rw [Nat.mul_assoc] at hE
    change E+1 ≤ (K+1)*((m+2)^d*2^h)
    rw [Nat.add_mul,Nat.one_mul]
    dsimp [A] at hA
    omega
  calc
    _ ≤ c*((K+1)*A)^c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = _ := by
      dsimp [A]
      simp only [Nat.mul_pow, ← Nat.pow_mul]
      rw [Nat.mul_comm h c]
      ac_rfl

/-- The size of a polynomially produced input may be substituted into
an exponential envelope without changing the exponent. -/
theorem polynomial_input_envelope (K d b m y h E : Nat)
    (hy : y ≤ b*(m+1)^b)
    (hE : E ≤ K*(y+2)^d*2^h) :
    E ≤ K*(b+2)^d*(m+2)^(b*d)*2^h := by
  have hp : 1 ≤ (m+2)^b := Nat.one_le_pow _ _ (by omega)
  have hy' := Nat.le_trans hy (Nat.mul_le_mul_left b
    (Nat.pow_le_pow_left (by omega : m+1 ≤ m+2) b))
  have hs : y+2 ≤ (b+2)*(m+2)^b := by
    rw [Nat.add_mul]
    have h₂ := Nat.mul_le_mul_left 2 hp
    omega
  calc
    E ≤ K*(y+2)^d*2^h := hE
    _ ≤ K*((b+2)*(m+2)^b)^d*2^h :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
    _ = _ := by simp only [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc]

#print axioms polynomial_envelope
#print axioms polynomial_input_envelope
/-- Absorb a polynomial of an explicit size plus an exponential allowance. -/
theorem polynomial_exponential_sum (C d m h : Nat) :
    C*(m+2^h+1)^d ≤ C*(m+2)^d*2^(d*h) := by
  have hb : m+2^h+1 ≤ (m+2)*2^h := by
    have hp := Nat.mul_le_mul_left (m+1) (Nat.two_pow_pos h)
    rw [Nat.mul_one] at hp
    rw [show m+2 = (m+1)+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  calc
    _ ≤ C*((m+2)*2^h)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm h d,Nat.mul_assoc]

/-- Sequential phases share one bound, charging the actual transition
and retained input rather than multiplying their running times. -/
theorem sequential_envelope (m P Q h g T S U V : Nat)
    (hT : T ≤ P*2^h) (hS : S ≤ P*2^h)
    (hU : U ≤ Q*2^g) (hV : V ≤ Q*2^g) :
    T+1+U ≤ (P+Q+m+2)*2^(h+g) ∧
      m+max S V+1 ≤ (P+Q+m+2)*2^(h+g) := by
  let W := 2^(h+g)
  have hh : 2^h ≤ W := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hg : 2^g ≤ W := Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have hT' := Nat.le_trans hT (Nat.mul_le_mul_left P hh)
  have hS' := Nat.le_trans hS (Nat.mul_le_mul_left P hh)
  have hU' := Nat.le_trans hU (Nat.mul_le_mul_left Q hg)
  have hV' := Nat.le_trans hV (Nat.mul_le_mul_left Q hg)
  have hw := Nat.mul_le_mul_left (m+2) (Nat.two_pow_pos (h+g))
  change (m+2)*1 ≤ (m+2)*W at hw
  rw [Nat.mul_one] at hw
  change T+1+U ≤ (P+Q+m+2)*W ∧ m+max S V+1 ≤ (P+Q+m+2)*W
  rw [show P+Q+m+2 = P+Q+(m+2) by omega,Nat.add_mul,Nat.add_mul]
  have hm : max S V ≤ P*W+Q*W := Nat.max_le_of_le_of_le (by omega) (by omega)
  omega

/-- One exponential allowance bounds both the preparation steps and its
polynomial state-space budget, including the additive overhead. -/
theorem preparation_envelope (c m h : Nat) :
    2^h+1 ≤ (c+2)*(m+2)^(c+1)*2^((c+1)*h) ∧
    c*(m+2^h+1)^c ≤ (c+2)*(m+2)^(c+1)*2^((c+1)*h) := by
  have he : 2^h ≤ 2^((c+1)*h) := by
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.add_mul,Nat.one_mul]; omega
  have hx : 1 ≤ (m+2)^(c+1) := Nat.one_le_pow _ _ (by omega)
  have hK : 2 ≤ (c+2)*(m+2)^(c+1) := by
    have hm := Nat.mul_le_mul (show 2 ≤ c+2 by omega) hx
    simpa using hm
  have hT := Nat.mul_le_mul hK he
  have hpos := Nat.two_pow_pos h
  refine ⟨by omega,?_⟩
  apply Nat.le_trans (polynomial_exponential_sum c c m h)
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  · apply Nat.pow_le_pow_right (by decide)
    rw [Nat.add_mul,Nat.one_mul]; omega

#print axioms polynomial_exponential_sum
#print axioms sequential_envelope
#print axioms preparation_envelope
end GIR.Complexity
