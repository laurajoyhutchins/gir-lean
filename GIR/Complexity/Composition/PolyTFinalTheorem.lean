import GIR.Complexity.Composition.PolyTFrozenLowering
import GIR.Complexity.Composition.PolyTContractCounter

/-! Final frozen acceptance: one fixed compiled Program, exact on arbitrary
finite CNF, uniformly subexponential on every width-at-most-three CNF. -/
namespace GIR.Complexity.PolyTFinalTheorem
open Groundwork GIR.Contract.V1 PolyTContractCounter PolyTFrozenLowering

theorem concrete_lowering : ∃ (P : Program) (a c : Nat), ∀ (x : Word) (T S b : Nat), wordCounter.Runs x T S b →
      HaltsWithin P x (encodeAnswer b) (a*(T+1)*(x.length+S+1)^c) := by
  letI := wordCounterCompiler
  exact exists_contract_lower wordCounter

noncomputable def theMachine : Program := Classical.choose concrete_lowering

theorem theMachine_accepts : Accepts theMachine := by
  obtain ⟨a,c,hlower⟩ := Classical.choose_spec concrete_lowering
  obtain ⟨K,d,H,G,hH,hG,hwidth⟩ := wordCounter_narrow
  exact FinalAcceptance.accepts_of_runs wordCounter theMachine K d a c H G hH hG
    hwidth wordCounter_wide (fun F T S b h => hlower (encodeCNF F) T S b h)

#print axioms theMachine
#print axioms theMachine_accepts
end GIR.Complexity.PolyTFinalTheorem
