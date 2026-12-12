import GIR.Complexity.Composition.PolyTFrozenLowering
import GIR.Complexity.Composition.PolyTContractCounter

/-! Final frozen acceptance: one fixed compiled Program, exact on arbitrary
finite CNF, uniformly subexponential on every width-at-most-three CNF. -/
namespace GIR.Complexity.PolyTFinalTheorem
open Groundwork GIR.Contract.V1 PolyTContractCounter PolyTFrozenLowering

theorem wordCounter_exists_program_haltsWithin : ∃ (P : Program) (c : Nat), ∀ (x : Word) (T S b : Nat), wordCounter.Runs x T S b →
      HaltsWithin P x (encodeAnswer b) (c*(T+1)*(x.length+S+1)^c) := by
  letI := wordCounterCompiler
  exact exists_program_haltsWithin_of_runs wordCounter

noncomputable def theMachine : Program := Classical.choose wordCounter_exists_program_haltsWithin

theorem theMachine_accepts : Accepts theMachine := by
  obtain ⟨c,hlower⟩ := Classical.choose_spec wordCounter_exists_program_haltsWithin
  obtain ⟨K,d,H,hH,hwidth⟩ := wordCounter_runs_uniform_time_space_of_width3
  exact FinalAcceptance.accepts_of_runs wordCounter theMachine K d c H H hH hH
    hwidth wordCounter_runs_exact_of_not_width3 (fun F T S b h => hlower (encodeCNF F) T S b h)

#print axioms theMachine
#print axioms theMachine_accepts
end GIR.Complexity.PolyTFinalTheorem
