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

-- The dyadic extension preserves the small-input schedule.
example : scheduleScale 1000 = 3 := by decide
example : scheduleScale 1000000 = 4 := by decide

-- Quantitative growth in both directions, without evaluating enormous n.
example (n : Nat) : (n+2).log2 < (2*scheduleScale n)^21 :=
  scheduleScale_log_lt_scaled_power n
example : ∃ N : Nat, ∀ n ≥ N, (scheduleScale n)^21 ≤ (n+2).log2 :=
  scheduleScale_power_le_log_eventually

end GIRTests
