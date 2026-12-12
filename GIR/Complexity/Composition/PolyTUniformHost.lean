import GIRHostResult
import GIR.Complexity.Asymptotics.UniformGrowth

/-! Uniform finite-machine bound from the recovered host compiler.
No new compiler, no per-rate machine, no arbitrary time oracle. The
caller still has to establish exact runs and their reachable-state size
for the concrete GIR counter. -/
namespace GIR.Complexity.PolyTUniformHost
open Groundwork Turing

/-- Both the step count and the largest reachable state may have
sublinear exponents. A fixed compiler overhead preserves that form. -/
theorem host_cost_le (K d a c n L T S f g : Nat)
    (hT : T ≤ K*(n+L+3)^d*2^f)
    (hS : S ≤ K*(n+L+3)^d*2^g) :
    a*(T+1)*(L+S+1)^c ≤
      a*(K+1)^(c+1)*(n+L+3)^((d+1)*(c+1))*2^(f+c*g) := by
  let X := n+L+3
  let A := (K+1)*X^(d+1)
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hXp : X^d ≤ X^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hx : X ≤ X^(d+1) := by
    rw [pow_succ]
    have hp : 1 ≤ X^d := Nat.one_le_pow _ _ (by omega)
    simpa using Nat.mul_le_mul_right X hp
  have hxT : 1 ≤ X^(d+1)*2^f := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  have hxS : L+1 ≤ X^(d+1)*2^g := by
    have h₁ : X^(d+1) ≤ X^(d+1)*2^g := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    exact (show L+1 ≤ X by dsimp [X]; omega).trans (hx.trans h₁)
  have hT' : T ≤ K*X^(d+1)*2^f := hT.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hXp))
  have hS' : S ≤ K*X^(d+1)*2^g := hS.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hXp))
  have hAt : A*2^f = K*X^(d+1)*2^f + X^(d+1)*2^f := by dsimp [A]; ring
  have hAs : A*2^g = K*X^(d+1)*2^g + X^(d+1)*2^g := by dsimp [A]; ring
  have ht : T+1 ≤ A*2^f := by rw [hAt]; omega
  have hs : L+S+1 ≤ A*2^g := by rw [hAs]; omega
  calc
    _ ≤ a*(A*2^f)*(A*2^g)^c :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) (Nat.pow_le_pow_left hs _)
    _ = a*(K+1)^(c+1)*X^((d+1)*(c+1))*2^(f+c*g) := by
      dsimp [A]
      simp only [Nat.mul_pow, ← pow_mul]
      rw [show (K+1)^(c+1) = (K+1)^c*(K+1) by rw [pow_succ],
        show X^((d+1)*(c+1)) = X^((d+1)*c)*X^(d+1) by
          rw [Nat.mul_add, Nat.mul_one, pow_add],
        show (2:Nat)^(f+c*g) = 2^f*2^(g*c) by rw [Nat.mul_comm c g, pow_add]]
      ac_rfl

/-- One fixed finite-alphabet machine and one fixed polynomial degree,
chosen before p/q, for any actual certified stepped counter. The domain
and result are not changed. This is a compiler composition theorem, not
a claim that the concrete GIR counter already has an `IsPolyT` instance. -/
theorem exists_tm_outputsInTime_uniform {β : Type} [Enc β]
    (M : Stepped (List Bool) β) [IsPolyT M]
    (K d : Nat) (f g : Nat → Nat) (hf : SublinearExponent f) (hg : SublinearExponent g) :
    ∃ (N : TM2ComputableAux Bool Groundwork.TM.Sym) (D : Nat),
      (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ p q : Nat, 0 < p → 0 < q → ∃ C : Nat, 0 < C ∧
      ∀ (x : List Bool) (n T S : Nat) (b : β), n ≤ x.length →
        M.Runs x T S b →
        T ≤ K*(n+x.length+3)^d*2^(f n) →
        S ≤ K*(n+x.length+3)^d*2^(g n) →
        Nonempty (TM2OutputsInTime N.tm (x.map N.inputAlphabet.invFun)
          (some ((wd (some b)).map N.outputAlphabet.invFun))
          (C*(x.length+1)^D*2^((p*n+q-1)/q))) := by
  obtain ⟨N,c,hfinite,hrun⟩ := exists_tm_result M
  let D := (d+1)*(c+1)
  let H := fun n => f n+c*g n
  have hH : SublinearExponent H := sublinearExponent_add hf (sublinearExponent_mul c hg)
  refine ⟨N,D,hfinite,?_⟩
  intro p q hp hq
  obtain ⟨C,hC,hbound⟩ := sublinearEnvelope_rational (c*(K+1)^(c+1)) D hH p q hp hq
  refine ⟨C,hC,?_⟩
  intro x n T S b hn hr ht hs
  obtain ⟨run⟩ := hrun x T S b hr
  have hb := host_cost_le K d c c n x.length T S (f n) (g n) ht hs
  have h := hb.trans (hbound n x.length hn)
  exact ⟨⟨run.toEvalsTo,run.steps_le_m.trans h⟩⟩

#print axioms host_cost_le
#print axioms exists_tm_outputsInTime_uniform
end GIR.Complexity.PolyTUniformHost
