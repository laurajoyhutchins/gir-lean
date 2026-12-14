import GIR.Complexity.Asymptotics.UniformResources
import GIR.Complexity.Composition.PolyTContractCounter
import GIR.Complexity.Parameters.UniformParameters
import GIR.Complexity.Composition.ConstructiveResourceProfile

namespace GIRTests

open Groundwork GIR.Complexity GIR.Contract.V1

/-- The resource abstraction is definitionally the original statement,
including a shared exponent and both bounds on the same run. -/
example (M : Stepped Word Nat) :
    ExactSubexponentialOn M width3 encodeCNF cnfCount
      CNF.n (fun F => F.n + (encodeCNF F).length + 3) ↔
    (∃ K d : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ F : CNF, width3 F → ∃ T S,
        M.Runs (encodeCNF F) T S (cnfCount F) ∧
        T ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n) ∧
        S ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n)) :=
  Iff.rfl

example {M : Stepped Word Nat} {w : Word} {b E : Nat} :
    RunsWithin M w b E ↔ M.Runs w E E b :=
  runsWithin_iff_runs

-- Monotone binary-search boundaries, including the fallback and ties.
example : selectBudget id 20 = 10 := by decide
example : selectBudget (fun _ => 0) 31 = 31 := by decide
example : selectBudget (fun _ => 100) 31 = 3 := by decide
example : Monotone placementSlackExponent := placementSlackExponent_mono
example (B : Nat → Nat) (hB : Monotone B) (L s : Nat)
    (hs : s ≤ L) (hb : 2*B s ≤ L) : s ≤ selectBudget B L :=
  selectBudget_maximal B hB L s hs hb
example : scheduleScale 1000 = 3 := by decide
example : scheduleScale 1000000 = 3 := by decide

example (n : Nat) (h : 2*placementSlackExponent 3 ≤ (n+2).log2) :
    2*placementSlackExponent (scheduleScale n) ≤ (n+2).log2 :=
  scheduleScale_admissible n h
example (S : Nat) : ∃ N : Nat, ∀ n ≥ N, S ≤ scheduleScale n :=
  scheduleScale_eventually_ge S

-- The actual tightened threshold, not a separate reporting estimate.
example (g k : Nat) (hg : 2 ≤ g) (hK : 2 ≤ g^(2*k)) :
    GIR.Geography.schemeSlack g k ≤ 16*(g^(2*k))^4 :=
  schemeSlack_le_colorPower g k hg hK
example : GIR.RobustRetrieval.retrievalGap 3 = 27 := by decide
example : GIR.RobustRetrieval.universalK 3 = 81 := by decide
example (q m : Nat) (hm : 0 < m)
    (h : GIR.RobustRetrieval.gapFits q m) :
    GIR.RobustRetrieval.retrievalGap q ≤ m :=
  GIR.RobustRetrieval.retrievalGap_minimal q m hm h
example (n s : Nat) (hs : 3 ≤ s) :
    (∃ m, jointParameterFits n s m) ↔
      2*placementSlackExponent s ≤ (n+2).log2 :=
  jointParameterFits_iff n s hs
example : budgetSearchRounds 1000000 = 20 := by decide

-- The generic optimizer deliberately permits a nonmonotone objective.
open GIR.Complexity.PolyTResourceOptimizer in
example : (List.range 11).foldl
    (resourceStep (fun s => ((s-6)^2+(6-s)^2,s)) 3 10) 10 = 6 := by decide

-- Equal primary objectives are settled by the live workspace exponent.
open GIR.Complexity.PolyTResourceOptimizer in
example : (List.range 11).foldl
    (resourceStep (fun s => (7,(s-5)^2+(5-s)^2)) 3 10) 10 = 5 := by decide

open GIR.Complexity.PolyTResourceOptimizer in
example (w : ResourceWeights) :
    SublinearExponent (fun n => compiledExponentAt w n (resourceOptimalScale w n)) :=
  optimizedExponent_sublinear w

-- A large coefficient must not inflate the computed contraction degree.
example : (GIR.Complexity.PolyTContractionRun.contractionBudgetPolynomial
    (PBWitness.const 1000000)).degree = 3 := by decide

example : (GIR.Complexity.PolyTContractionRun.contractionBudgetPolynomial
    (PBWitness.id'.mul PBWitness.id')).degree = 4 := by decide

open GIR.Complexity.ConstructiveResourceProfile in
example (p : Producers)
    (w : GIR.Complexity.ConstructiveHost.Witness
      (GIR.Complexity.PolyTContractCounter.wordCounter.mapOut
        GIR.Complexity.ContractAnswer.answer)) :
    (p.weights w).compilerOverheadDegree = w.overheadPolynomial.degree := rfl

end GIRTests
