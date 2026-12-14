import GIR.Complexity.Composition.PolyTFrozenLowering
import GIR.Complexity.Composition.PolyTContractCounter

/-! Final frozen acceptance: one fixed compiled Program, exact on arbitrary
finite CNF, uniformly subexponential on every width-at-most-three CNF. -/
namespace GIR.Complexity.PolyTFinalTheorem
open Groundwork GIR.Contract.V1 PolyTContractCounter PolyTFrozenLowering

theorem wordCounter_compiles_with_polynomial_overhead : ∃ (P : Program) (a c : Nat), ∀ (x : Word) (T S b : Nat), wordCounter.Runs x T S b →
      HaltsWithin P x (encodeAnswer b) (a*(T+1)*(x.length+S+1)^c) := by
  let := wordCounterCompiler
  exact exists_compiled_program_with_polynomial_overhead wordCounter

noncomputable def theMachine : Program := Classical.choose wordCounter_compiles_with_polynomial_overhead

theorem theMachine_accepts : Accepts theMachine := by
  obtain ⟨a,c,hlower⟩ := Classical.choose_spec wordCounter_compiles_with_polynomial_overhead
  obtain ⟨K,d,H,G,hH,hG,hwidth⟩ := wordCounter_exact_subexponential_on_width3
  exact FinalAcceptance.accepts_of_runs wordCounter theMachine K d a c H G hH hG
    hwidth wordCounter_exact_above_width3 (fun F T S b h => hlower (encodeCNF F) T S b h)

/-- Expose the composed time envelope for the same chosen machine before
weakening it to arbitrary positive rational exponential rates. The two
typed exponents are retained independently; this is not a bound on
compiled peak storage. -/
theorem theMachine_rate_envelope :
    ∃ (K d a c : Nat) (H G : Nat → Nat),
      SublinearExponent H ∧ SublinearExponent G ∧ PolyTDFS.counterExponentShape H G ∧
      ∀ F : CNF, width3 F →
        HaltsWithin theMachine (encodeCNF F) (encodeAnswer (cnfCount F))
          (a*(K+1)^(c+1)*(F.n+(encodeCNF F).length+3)^((d+1)*(c+1))*
            2^(H F.n+c*G F.n)) := by
  obtain ⟨a,c,hlower⟩ := Classical.choose_spec wordCounter_compiles_with_polynomial_overhead
  obtain ⟨K,d,H,G,hH,hG,hshape,hwidth⟩ := wordCounter_exact_subexponential_on_width3_profile
  refine ⟨K,d,a,c,H,G,hH,hG,hshape,?_⟩
  intro F hw
  obtain ⟨T,S,hRun,hT,hS⟩ := hwidth F hw
  obtain ⟨run⟩ := hlower (encodeCNF F) T S (cnfCount F) hRun
  have hBudget := PolyTUniformHost.host_cost_le K d a c F.n (encodeCNF F).length
    T S (H F.n) (G F.n) hT hS
  exact ⟨⟨run.toEvalsTo,run.steps_le_m.trans hBudget⟩⟩

theorem theMachine_split_time_envelope :
    ∃ (K d a c : Nat) (H G : Nat → Nat),
      SublinearExponent H ∧ SublinearExponent G ∧
      ∀ F : CNF, width3 F →
        HaltsWithin theMachine (encodeCNF F) (encodeAnswer (cnfCount F))
          (a*(K+1)^(c+1)*(F.n+(encodeCNF F).length+3)^((d+1)*(c+1))*
            2^(H F.n+c*G F.n)) := by
  obtain ⟨K,d,a,c,H,G,hH,hG,_,hr⟩ := theMachine_rate_envelope
  exact ⟨K,d,a,c,H,G,hH,hG,hr⟩

#print axioms theMachine_rate_envelope

/-- A single finite deterministic program counts all finite CNFs exactly
and runs uniformly subexponentially on all CNFs of width at most three. -/
theorem exists_subexponential_countSAT :
    ∃ M : Program, ExactOn M (fun _ => True) ∧ UniformOn M width3 :=
  ⟨theMachine, theMachine_accepts⟩

#print axioms exists_subexponential_countSAT
#print axioms theMachine
#print axioms theMachine_accepts
#print axioms theMachine_split_time_envelope
end GIR.Complexity.PolyTFinalTheorem
