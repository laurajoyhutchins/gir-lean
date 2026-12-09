import GIR.Complexity.Machine.CostedPlan
import GIR.Complexity.Machine.CoarseSimulationBlocks

/-! The first existing routine admitted behind a semantic boundary.
Only this backend adapter mentions its physical representation. The
input still requires unary words already prepared, and the output is
not a general-purpose arithmetic ABI. -/
namespace GIR.Complexity.CostedPlan

open OAI.Algorithms.SubexponentialSAT StructuredCalls
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.RobustRetrieval CoarseSimulation

abbrev BinomialInput := Nat × Nat

def binomialInput : Boundary 8 16 BinomialInput :=
  fun X a st => a.2 ≤ a.1 ∧ a.1+2 ≤ X ∧
    ∃ regs : Fin 8 → Bool, st = BinomialInputPreparation.rawState regs a.1 a.2

def binomialOutput : Boundary 8 16 (Nat × Nat) :=
  fun _ a st =>
    BinaryArithmetic.toNat (st.stacks 0) = a.1 ∧
    BinaryArithmetic.toNat (st.stacks 2) = a.2 ∧
    st.stacks 15 = []

/-- Reuse the existing measured routine, not a new arithmetic machine. -/
def binomialPlan : Plan 3000 5 binomialInput binomialOutput :=
  ofBlock (.call BinomialInputPreparation.program)
    (fun a => statsRun a.1 a.2) (by
      intro X a st ha
      obtain ⟨hd,hX,regs,rfl⟩ := ha
      obtain ⟨t,e,hr,hcoef,hsum,hclear⟩ :=
        binomial_block regs a.1 a.2 X hd hX
      exact ⟨t,e,hr,hcoef,hsum,hclear⟩)

#print axioms binomialPlan
end GIR.Complexity.CostedPlan
