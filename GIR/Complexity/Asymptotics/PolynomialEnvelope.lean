import Lean.Elab.Tactic.Omega

namespace GIR.Complexity

/-- Fixed polynomial postprocessing preserves a polynomial times a
sublinear exponential envelope. The polynomial acts on the charged
numerical dimension, not its bit length. -/
theorem polynomial_envelope_coeff (K d A c m h E : Nat)
    (hE : E ≤ K * (m+2)^d * 2^h) :
    A*(E+1)^c ≤ A*(K+1)^c*(m+2)^(d*c)*2^(c*h) := by
  let X := (m+2)^d * 2^h
  have hA : 1 ≤ X := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  have hb : E+1 ≤ (K+1)*X := by
    rw [Nat.mul_assoc] at hE
    change E+1 ≤ (K+1)*((m+2)^d*2^h)
    rw [Nat.add_mul,Nat.one_mul]
    dsimp [X] at hA
    omega
  calc
    _ ≤ A*((K+1)*X)^c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = _ := by
      dsimp [X]
      simp only [Nat.mul_pow, ← Nat.pow_mul]
      rw [Nat.mul_comm h c]
      ac_rfl

/-- Specialization to the common PB witness convention. -/
theorem polynomial_envelope (K d c m h E : Nat)
    (hE : E ≤ K * (m+2)^d * 2^h) :
    c*(E+1)^c ≤ c*(K+1)^c*(m+2)^(d*c)*2^(c*h) :=
  polynomial_envelope_coeff K d c c m h E hE

/-- The size of a polynomially produced input may be substituted into
an exponential envelope without changing the exponent. -/
theorem polynomial_input_envelope_coeff (K d A b m y h E : Nat)
    (hy : y ≤ A*(m+1)^b)
    (hE : E ≤ K*(y+2)^d*2^h) :
    E ≤ K*(A+2)^d*(m+2)^(b*d)*2^h := by
  have hp : 1 ≤ (m+2)^b := Nat.one_le_pow _ _ (by omega)
  have hy' := Nat.le_trans hy (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left (by omega : m+1 ≤ m+2) b))
  have hs : y+2 ≤ (A+2)*(m+2)^b := by
    rw [Nat.add_mul]
    have h₂ := Nat.mul_le_mul_left 2 hp
    omega
  calc
    E ≤ K*(y+2)^d*2^h := hE
    _ ≤ K*((A+2)*(m+2)^b)^d*2^h :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
    _ = _ := by simp only [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc]

theorem polynomial_input_envelope (K d b m y h E : Nat)
    (hy : y ≤ b*(m+1)^b)
    (hE : E ≤ K*(y+2)^d*2^h) :
    E ≤ K*(b+2)^d*(m+2)^(b*d)*2^h :=
  polynomial_input_envelope_coeff K d b b m y h E hy hE

#print axioms polynomial_envelope_coeff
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

#print axioms polynomial_exponential_sum
end GIR.Complexity


namespace GIR

/-- Coefficient and degree are independent. The base is explicit so that
encoded length plus one and the uniform input base cannot be confused. -/
abbrev PolynomialEnvelope := Nat × Nat

namespace PolynomialEnvelope

def eval (p : PolynomialEnvelope) (base : Nat) : Nat :=
  p.1 * base ^ p.2

/-- A polynomial certificate expressed at its actual input base, with a
separate nonnegative binary exponent. Sublinearity belongs to the proof
about this exponent, not to the numerical representation. -/
def exponential (p : PolynomialEnvelope) (H : Nat → Nat)
    (n base : Nat) : Nat := p.eval base * 2^(H n)

@[simp] theorem eval_pair (K d base : Nat) :
    eval (K,d) base = K*base^d := rfl

@[simp] theorem exponential_pair (K d : Nat) (H : Nat → Nat) (n base : Nat) :
    exponential (K,d) H n base = K*base^d*2^(H n) := rfl

end PolynomialEnvelope
end GIR
