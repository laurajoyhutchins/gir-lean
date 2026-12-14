import GIR.Complexity.Composition.NumberedMachine

/-! Canonical acceptance: the closed numbered Program, exact on arbitrary
finite CNF, uniformly subexponential on every width-at-most-three CNF. -/
namespace GIR.Complexity.PolyTFinalTheorem
open Groundwork GIR.Contract.V1 PolyTContractCounter

/-- The canonical machine is the actual closed numbered compiler output.
The final theorem no longer selects a Program from an existential proof. -/
def theMachine : Program := ConstructiveHost.executableMachine

theorem theMachine_accepts : Accepts theMachine :=
  ConstructiveHost.executableMachine_accepts

/-- The compatibility bound concerns the canonical machine itself. -/
theorem wordCounter_compiles_with_polynomial_overhead :
    ∃ (P : Program) (a c : Nat), ∀ (x : Word) (T S b : Nat), wordCounter.Runs x T S b →
      HaltsWithin P x (encodeAnswer b) (a*(T+1)*(x.length+S+1)^c) := by
  obtain ⟨c,hc⟩ := ConstructiveHost.compileCounter_within
    ConstructiveHost.concreteWordCounterNumbered
  refine ⟨theMachine,c,c,?_⟩
  intro x T S b h
  change HaltsWithin ConstructiveHost.executableMachine x (encodeAnswer b) _
  rw [← ConstructiveHost.concreteHost_program_eq]
  exact hc x T S b h

/-- The composed time envelope of the actual numbered machine.
The typed time and workspace exponents remain independent. -/
theorem theMachine_split_time_envelope :
    ∃ (K d a c : Nat) (H G : Nat → Nat),
      SublinearExponent H ∧ SublinearExponent G ∧
      ∀ F : CNF, width3 F →
        HaltsWithin theMachine (encodeCNF F) (encodeAnswer (cnfCount F))
          (a*(K+1)^(c+1)*(F.n+(encodeCNF F).length+3)^((d+1)*(c+1))*
            2^(H F.n+c*G F.n)) := by
  obtain ⟨K,d,H,G,hH,hG,hr⟩ :=
    ConstructiveHost.executableMachine_uniform_time_envelope
  exact ⟨K,d,ConstructiveHost.concreteHostWitness.overheadPolynomial.scale,
    ConstructiveHost.concreteHostWitness.overheadPolynomial.degree,H,G,hH,hG,hr⟩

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
