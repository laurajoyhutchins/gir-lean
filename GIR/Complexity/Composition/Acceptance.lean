import GIR.Contract.Encoding
import GIR.Complexity.Composition.PolyTUniformHost

/-! Acceptance composition for the canonical V1 contract.
This conditional theorem is instantiated by the final GIR acceptance theorem.
Discharge its premises with the *same* concrete raw-input counter and
compiled Boolean-stack program. Do not admit premises as axioms. -/
namespace GIR.Complexity.FinalAcceptance

open GIR.Contract.V1 Groundwork
open GIR.Complexity.PolyTUniformHost

/-- The original ambient dimension is explicitly present in the contract word. -/
private theorem ambient_le_input (F : CNF) : F.n ≤ (encodeCNF F).length := by
  simp only [encodeCNF, unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

/-- The final acceptance composition. All run witnesses use the actual
Stepped semantics, including the bound on every reachable state. `lower`
is a concrete execution refinement, not an abstract cost function.
The width-three and wider-CNF branches use the same counter and program. -/
theorem accepts_of_runs
    (counter : Stepped Word Nat) (theMachine : Program)
    (K d a c : Nat) (f g : Nat → Nat)
    (hf : SublinearExponent f) (hg : SublinearExponent g)
    (widthThreeRuns : ∀ F : CNF, width3 F →
      ∃ T S : Nat, counter.Runs (encodeCNF F) T S (cnfCount F) ∧
        T ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(f F.n) ∧
        S ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(g F.n))
    (wideRuns : ∀ F : CNF, ¬ width3 F →
      ∃ T S : Nat, counter.Runs (encodeCNF F) T S (cnfCount F))
    (lower : ∀ (F : CNF) (T S b : Nat),
      counter.Runs (encodeCNF F) T S b →
      HaltsWithin theMachine (encodeCNF F) (encodeAnswer b)
        (a*(T+1)*((encodeCNF F).length+S+1)^c)) :
    Accepts theMachine := by
  constructor
  · intro F _
    by_cases hw : ContractInput.narrow (ContractInput.raw F) = true
    · obtain ⟨T,S,hRun,_,_⟩ := widthThreeRuns F ((ContractInput.narrow_exact F).mp hw)
      exact ⟨_,lower F T S (cnfCount F) hRun⟩
    · obtain ⟨T,S,hRun⟩ := wideRuns F (fun h => hw ((ContractInput.narrow_exact F).mpr h))
      exact ⟨_,lower F T S (cnfCount F) hRun⟩
  · intro p q hp hq
    let D := (d+1)*(c+1)
    let H := fun n => f n+c*g n
    have hH : SublinearExponent H :=
      sublinearExponent_add hf (sublinearExponent_mul c hg)
    obtain ⟨C,hC,hEnvelope⟩ := sublinearEnvelope_rational
      (a*(K+1)^(c+1)) D hH p q hp hq
    refine ⟨C,D,hC,?_⟩
    intro F hw
    obtain ⟨T,S,hRun,hT,hS⟩ := widthThreeRuns F hw
    obtain ⟨run⟩ := lower F T S (cnfCount F) hRun
    have hBudget := host_cost_le K d a c F.n (encodeCNF F).length T S
      (f F.n) (g F.n) hT hS
    exact ⟨⟨run.toEvalsTo,run.steps_le_m.trans
      (hBudget.trans (hEnvelope F.n (encodeCNF F).length (ambient_le_input F)))⟩⟩

#print axioms ambient_le_input
#print axioms accepts_of_runs

end GIR.Complexity.FinalAcceptance
