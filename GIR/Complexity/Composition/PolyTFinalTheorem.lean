import GIR.Complexity.Composition.PolyTFrozenLowering
import GIR.Complexity.Composition.PolyTContractCounter

/-! Final frozen acceptance: one fixed compiled Program, exact on arbitrary
finite CNF, uniformly subexponential on every width-at-most-three CNF. -/
namespace GIR.Complexity.PolyTFinalTheorem
open Groundwork GIR.Contract.V1 PolyTContractCounter PolyTFrozenLowering

/-- The encoded counter compiles to one finite program with a fixed
polynomial overhead in input length and carried-state size, linear in steps. -/
theorem wordCounter_compiles_with_polynomial_overhead :
    ∃ (P : Program) (c : Nat),
      ∀ (input : Word) (steps stateSize count : Nat),
        wordCounter.Runs input steps stateSize count →
        HaltsWithin P input (encodeAnswer count)
          (c * (steps + 1) * (input.length + stateSize + 1)^c) := by
  letI := wordCounterCompiler
  exact exists_compiled_program_with_polynomial_overhead wordCounter

noncomputable def theMachine : Program := Classical.choose wordCounter_compiles_with_polynomial_overhead

theorem theMachine_accepts : Accepts theMachine := by
  obtain ⟨c, hCompiled⟩ := Classical.choose_spec wordCounter_compiles_with_polynomial_overhead
  obtain ⟨K, d, H, hSublinear, hWidthThree⟩ := wordCounter_exact_subexponential_on_width3
  exact FinalAcceptance.accepts_of_runs wordCounter theMachine K d c H H hSublinear hSublinear
    hWidthThree wordCounter_exact_above_width3
    (fun F steps stateSize count hRun => hCompiled (encodeCNF F) steps stateSize count hRun)

#print axioms wordCounter_compiles_with_polynomial_overhead
/-- A single finite deterministic program counts all finite CNFs exactly
and runs uniformly subexponentially on all CNFs of width at most three. -/
theorem exists_subexponential_countSAT :
    ∃ M : Program, ExactOn M (fun _ => True) ∧ UniformOn M width3 :=
  ⟨theMachine, theMachine_accepts⟩

#print axioms exists_subexponential_countSAT
#print axioms theMachine
#print axioms theMachine_accepts
end GIR.Complexity.PolyTFinalTheorem
