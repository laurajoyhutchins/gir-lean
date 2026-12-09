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
end GIR.Complexity
