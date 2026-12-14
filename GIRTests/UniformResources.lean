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

example {M : Stepped Word Nat} {w : Word} {b T S : Nat} :
    RunsWithinTimeSpace M w b T S ↔ M.Runs w T S b :=
  runsWithinTimeSpace_iff_runs

example (M : Stepped Word Nat) :
    ExactSubexponentialTimeSpaceOn M width3 encodeCNF cnfCount
      CNF.n (fun F => F.n + (encodeCNF F).length + 3) ↔
    (∃ K d : Nat, ∃ H G : Nat → Nat, SublinearExponent H ∧ SublinearExponent G ∧
      ∀ F : CNF, width3 F → ∃ T S,
        M.Runs (encodeCNF F) T S (cnfCount F) ∧
        T ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n) ∧
        S ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(G F.n)) :=
  Iff.rfl

end GIRTests
