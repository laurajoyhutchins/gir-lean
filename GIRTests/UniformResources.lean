import GIR.Complexity.Asymptotics.UniformResources
import GIR.Complexity.Composition.PolyTContractCounter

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

-- A budget selector is independent of the resource function's monotonicity.
example : selectBudget (fun s => if s = 9 then 0 else 100) 10 = 9 := by decide
example : scheduleScale 1000 = 3 := by decide
example : scheduleScale 1000000 = 3 := by decide

example (n : Nat) (h : 2*placementSlackExponent 3 ≤ (n+2).log2) :
    2*placementSlackExponent (scheduleScale n) ≤ (n+2).log2 :=
  scheduleScale_admissible n h
example (S : Nat) : ∃ N : Nat, ∀ n ≥ N, S ≤ scheduleScale n :=
  scheduleScale_eventually_ge S

end GIRTests
