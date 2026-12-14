import GIR.Complexity.Composition.ConstructiveHost
import GIR.Complexity.Composition.PolyTResourceOptimizer

/-! Data-valued resource degrees for the actual typed counter and a supplied
numbered host. No choice of a PB witness is evaluated. -/
namespace GIR.Complexity.ConstructiveResourceProfile
open Groundwork Groundwork.Stepped GIR.Contract.V1
open PolyTResourceOptimizer PolyTDenseTraversal PolyTContractCounter ContractAnswer

structure Producers where
  preparation : PolyTPreparationRun.PreparationBudget
  radices : EncodedSize.SizeBound PolyTDenseTraversal.radices
  increment : PolyTContractionRun.IncrementBound

def Producers.weights (p : Producers)
    (w : ConstructiveHost.Witness (wordCounter.mapOut answer)) : ResourceWeights :=
  ⟨p.preparation.polynomial.degree,
    (dimensionBudgetPolynomial p.preparation p.radices).degree,
    (preparedSpacePolynomial p.increment).degree,
    w.overheadPolynomial.degree⟩

theorem typedProfile (p : Producers)
    (w : ConstructiveHost.Witness (wordCounter.mapOut answer)) :
    ExactSubexponentialTimeSpaceOnWith
      (fun H G =>
        H = (fun n => timeExponentAt (p.weights w) n (scheduleScale n)) ∧
        G = (fun n => spaceExponentAt (p.weights w) n (scheduleScale n)))
      wordCounter width3 encodeCNF cnfCount CNF.n
      (fun F => F.n + (encodeCNF F).length + 3) := by
  obtain ⟨K,d,H,G,hH,hG,hs,hr⟩ :=
    wordCounter_exact_subexponential_on_width3_profile_from _
      (PolyTDFS.sparsifiedCounter_exact_subexponential_on_rawCNF_profile_from _
        (PolyTDFS.sparsifiedCounter_exact_subexponential_profile_of
          p.preparation p.radices p.increment))
  exact ⟨K,d,H,G,hH,hG,hs,hr⟩

/-- The exact exponent weights apply to the supplied executable host.
This concerns the incumbent schedule, not yet the alternative optimizer. -/
theorem compiledProfile (p : Producers)
    (w : ConstructiveHost.Witness (wordCounter.mapOut answer)) :
    ∃ K d : Nat, ∀ F : CNF, width3 F →
      HaltsWithin (ConstructiveHost.program w) (encodeCNF F) (encodeAnswer (cnfCount F))
        (w.overheadPolynomial.scale*(K+1)^(w.overheadPolynomial.degree+1)*
          (F.n+(encodeCNF F).length+3)^((d+1)*(w.overheadPolynomial.degree+1))*
          2^(compiledExponentAt (p.weights w) F.n (scheduleScale F.n))) := by
  obtain ⟨K,d,H,G,_,_,⟨hH,hG⟩,hr⟩ := typedProfile p w
  refine ⟨K,d,?_⟩
  intro F hw
  obtain ⟨T,S,hRun,hT,hS⟩ := hr F hw
  have hc := ConstructiveHost.program_within_derived w (encodeCNF F) T S
    (answer (cnfCount F)) (mapOut_runs hRun)
  rw [answer_eq] at hc
  have hb := ConstructiveHost.programTime_uniform_le w K d F.n
    (encodeCNF F).length T S (H F.n) (G F.n) hT hS
  rw [hH,hG] at hb
  obtain ⟨run⟩ := hc
  exact ⟨⟨run.toEvalsTo,run.steps_le_m.trans hb⟩⟩

#print axioms typedProfile
#print axioms compiledProfile
end GIR.Complexity.ConstructiveResourceProfile
