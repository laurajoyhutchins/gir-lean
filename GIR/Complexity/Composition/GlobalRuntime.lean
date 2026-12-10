import GIR.Complexity.Asymptotics.GlobalRuntimeArithmetic
import GIR.Complexity.Asymptotics.UniformGrowth

namespace GIR.Complexity

/-- Conditional uniform arithmetic composition. All constants and exponent
functions precede the input and trace witnesses. The actual measured
machine must separately establish each premise. -/
theorem uniform_global_runtime (K d : Nat) (hK : 1 ≤ K)
    (f g : Nat → Nat) (hf : SublinearExponent f) (hg : SublinearExponent g) :
    ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n L setup finish visits controller leafTime workspace t : Nat,
      let A := K*(n+L+3)^d
      setup+finish ≤ A*2^(g n) →
      visits ≤ A*2^(f n) →
      controller ≤ A →
      leafTime ≤ A*2^(g n) →
      workspace ≤ A*2^(g n) →
      t ≤ setup+visits*(controller+leafTime+514*workspace)+finish →
      t ≤ 517*A^2*2^(H n) := by
  refine ⟨fun n => f n+g n, sublinearExponent_add hf hg, ?_⟩
  intro n L setup finish visits controller leafTime workspace t
  dsimp only
  have hA : 1 ≤ K*(n+L+3)^d := by
    have hp : 1 ≤ (n+L+3)^d := Nat.one_le_pow _ _ (by omega)
    exact Nat.mul_le_mul hK hp
  exact GlobalRuntimeArithmetic.total_le _ _ _ _ _ _ _ _ _ _ hA

#print axioms uniform_global_runtime
/-- Close the arithmetic part of the acceptance contract with the actual
input length, including every finite small input. No machine or resource
witness may depend on p/q: only the bounding constant does. The premises
are exactly the existing global composition inequalities, not new costs. -/
theorem uniform_global_runtime_rational (K d : Nat) (hK : 1 ≤ K)
    (f g : Nat → Nat) (hf : SublinearExponent f) (hg : SublinearExponent g)
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    ∃ C : Nat, 0 < C ∧
      ∀ n L setup finish visits controller leafTime workspace t : Nat,
      n ≤ L →
      let A := K*(n+L+3)^d
      setup+finish ≤ A*2^(g n) →
      visits ≤ A*2^(f n) →
      controller ≤ A →
      leafTime ≤ A*2^(g n) →
      workspace ≤ A*2^(g n) →
      t ≤ setup+visits*(controller+leafTime+514*workspace)+finish →
      t ≤ C*(L+1)^(2*d)*2^((p*n+q-1)/q) := by
  obtain ⟨H,hH,hbound⟩ := uniform_global_runtime K d hK f g hf hg
  obtain ⟨C,hC,hRate⟩ := sublinearEnvelope_rational (517*K^2) (2*d) hH p q hp hq
  refine ⟨C,hC,?_⟩
  intro n L setup finish visits controller leafTime workspace t hn
  dsimp only
  intro hs hv hc hl hw ht
  have hb := hbound n L setup finish visits controller leafTime workspace t hs hv hc hl hw ht
  have he : 517*(K*(n+L+3)^d)^2 = (517*K^2)*(n+L+3)^(2*d) := by
    rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm d 2,Nat.mul_assoc]
  change t ≤ 517*(K*(n+L+3)^d)^2*2^(H n) at hb
  rw [he] at hb
  exact Nat.le_trans hb (hRate n L hn)

#print axioms uniform_global_runtime_rational
end GIR.Complexity
