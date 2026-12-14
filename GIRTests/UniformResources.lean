import GIR.Complexity.Asymptotics.UniformResources
import GIR.Complexity.Composition.PolyTContractCounter
import GIR.Complexity.Parameters.UniformParameters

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
example : placementSlackExponent 3 = 2781444100 := by decide
example : GIR.RobustRetrieval.universalK 972 = 43460064 := by decide
example : GIR.RobustRetrieval.retrievalDoublings 972 = 46 := by decide
example (q t : Nat) (ht : 0 < t)
    (h : GIR.RobustRetrieval.packetPrefactor q t ≤ 2^(t+1)) :
    GIR.RobustRetrieval.retrievalDoublings q ≤ t :=
  GIR.RobustRetrieval.retrievalDoublings_minimal q t ht h
example : budgetSearchRounds 1000000 = 20 := by decide

end GIRTests
