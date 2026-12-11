import GIR.Complexity.Asymptotics.UniformGrowth

namespace GIR.Complexity

/-- Sequential visits multiply their time envelopes, while a retained
frontier and a leaf workspace add their state-size envelopes. The extra
unit is the actual loop transition (and final tag). -/
theorem visit_envelope (K J d e m h g V T S : Nat)
    (hv : V ≤ K*(m+2)^d*2^h)
    (ht : T ≤ J*(m+2)^e*2^g)
    (hs : S ≤ K*(m+2)^d*2^h) :
    V*(T+1) ≤ (K+1)*(J+1)*(m+2)^(d+e)*2^(h+g) ∧
    S+T+1 ≤ (K+1)*(J+1)*(m+2)^(d+e)*2^(h+g) := by
  let A := (m+2)^d*2^h
  let B := (m+2)^e*2^g
  have ha : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  have hb : 1 ≤ B := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  have hv' : V ≤ K*A := by simpa [A,Nat.mul_assoc] using hv
  have hs' : S ≤ K*A := by simpa [A,Nat.mul_assoc] using hs
  have ht' : T ≤ J*B := by simpa [B,Nat.mul_assoc] using ht
  have hA : K*A+1 ≤ (K+1)*A := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add_left ha _
  have hB : J*B+1 ≤ (J+1)*B := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add_left hb _
  have he : ((K+1)*A)*((J+1)*B) = (K+1)*(J+1)*(m+2)^(d+e)*2^(h+g) := by
    dsimp [A,B]
    rw [Nat.pow_add,Nat.pow_add]
    ac_rfl
  rw [← he]
  constructor
  · exact Nat.mul_le_mul (Nat.le_trans hv' (Nat.mul_le_mul_right A (Nat.le_succ K))) (Nat.le_trans (Nat.add_le_add_right ht' 1) hB)
  · have h₁ : S+1 ≤ (K+1)*A := Nat.le_trans (Nat.add_le_add_right hs' 1) hA
    have h₂ : T+1 ≤ (J+1)*B := Nat.le_trans (Nat.add_le_add_right ht' 1) hB
    calc
      S+T+1 ≤ (S+1)*(T+1) := by rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul h₁ h₂

/-- The same exponent is sublinear for a fixed schedule, not an accuracy-
indexed family of algorithms. -/
theorem uniform_visit_envelope (K J d e : Nat) (H G : Nat → Nat)
    (hH : SublinearExponent H) (hG : SublinearExponent G) :
    ∃ L D : Nat, ∃ E : Nat → Nat, SublinearExponent E ∧
      ∀ n m V T S : Nat,
        V ≤ K*(m+2)^d*2^(H n) → T ≤ J*(m+2)^e*2^(G n) →
        S ≤ K*(m+2)^d*2^(H n) →
        V*(T+1) ≤ L*(m+2)^D*2^(E n) ∧ S+T+1 ≤ L*(m+2)^D*2^(E n) := by
  exact ⟨(K+1)*(J+1),d+e,fun n => H n+G n,sublinearExponent_add hH hG,
    fun n m V T S => visit_envelope K J d e m (H n) (G n) V T S⟩

#print axioms visit_envelope
#print axioms uniform_visit_envelope
end GIR.Complexity
