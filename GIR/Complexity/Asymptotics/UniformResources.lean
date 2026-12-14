import GIR.Complexity.Asymptotics.UniformGrowth
import GIR.Complexity.Asymptotics.PolynomialEnvelope
import StepMachines.Prog.Stepped

namespace GIR.Complexity

open Groundwork

/-- A single choice of constant, polynomial degree and sublinear exponent
works for the entire property. The bound takes the original variable count
and the explicit polynomial base as separate arguments. -/
abbrev UniformSubexponentialResources
    (property : (Nat → Nat → Nat) → Prop) : Prop :=
  ∃ K d : Nat, ∃ H : Nat → Nat,
    SublinearExponent H ∧
    property (PolynomialEnvelope.exponential (K,d) H)

/-- One successful run, with independently bounded step count and
reachable-state size. Both allowances certify the same execution. -/
abbrev RunsWithinTimeSpace {α β : Type} (M : Stepped α β)
    (input : α) (output : β) (time space : Nat) : Prop :=
  ∃ steps stateSize : Nat,
    M.Runs input steps stateSize output ∧
    steps ≤ time ∧ stateSize ≤ space

/-- The equal-allowance specialization of the same run certificate. -/
abbrev RunsWithin {α β : Type} (M : Stepped α β)
    (input : α) (output : β) (bound : Nat) : Prop :=
  RunsWithinTimeSpace M input output bound bound

/-- Exact output on the stated domain and a uniform bound on the same
computation's time and state size. The polynomial base is explicit to
preserve each representation's original resource convention. -/
abbrev ExactSubexponentialOn {ι α β : Type} (M : Stepped α β)
    (domain : ι → Prop) (encode : ι → α) (answer : ι → β)
    (variableCount inputBase : ι → Nat) : Prop :=
  UniformSubexponentialResources fun bound =>
    ∀ x : ι, domain x →
      RunsWithin M (encode x) (answer x) (bound (variableCount x) (inputBase x))

/-- Both formulations use the same upper-bound operational semantics. -/
theorem runsWithinTimeSpace_iff_runs {α β : Type} {M : Stepped α β}
    {input : α} {output : β} {time space : Nat} :
    RunsWithinTimeSpace M input output time space ↔ M.Runs input time space output := by
  constructor
  · rintro ⟨T, S, hRun, hT, hS⟩
    exact hRun.mono hT hS
  · intro h
    exact ⟨time, space, h, le_rfl, le_rfl⟩

theorem runsWithin_iff_runs {α β : Type} {M : Stepped α β}
    {input : α} {output : β} {bound : Nat} :
    RunsWithin M input output bound ↔ M.Runs input bound bound output :=
  runsWithinTimeSpace_iff_runs

/-- Independent uniform sublinear exponents for time and reachable-state space.
The polynomial factor remains shared. -/
abbrev UniformSubexponentialTimeSpace
    (property : (Nat → Nat → Nat) → (Nat → Nat → Nat) → Prop) : Prop :=
  ∃ K d : Nat, ∃ H G : Nat → Nat,
    SublinearExponent H ∧ SublinearExponent G ∧
    property (PolynomialEnvelope.exponential (K,d) H)
      (PolynomialEnvelope.exponential (K,d) G)

abbrev ExactSubexponentialTimeSpaceOn {ι α β : Type} (M : Stepped α β)
    (domain : ι → Prop) (encode : ι → α) (answer : ι → β)
    (variableCount inputBase : ι → Nat) : Prop :=
  UniformSubexponentialTimeSpace fun time space =>
    ∀ x : ι, domain x → RunsWithinTimeSpace M (encode x) (answer x)
      (time (variableCount x) (inputBase x)) (space (variableCount x) (inputBase x))

/-- The uniform envelope as computational data. The property is checked
against exactly the retained coefficient, degree and exponent. -/
structure UniformResourceWitness (property : (Nat → Nat → Nat) → Prop) where
  coefficient : Nat
  degree : Nat
  exponent : Nat → Nat
  sublinear : SublinearExponent exponent
  sound : property (PolynomialEnvelope.exponential (coefficient,degree) exponent)

namespace UniformResourceWitness

def bound {property : (Nat → Nat → Nat) → Prop}
    (w : UniformResourceWitness property) (n inputBase : Nat) : Nat :=
  PolynomialEnvelope.exponential (w.coefficient,w.degree) w.exponent n inputBase

theorem toUniform {property : (Nat → Nat → Nat) → Prop}
    (w : UniformResourceWitness property) : UniformSubexponentialResources property :=
  ⟨w.coefficient,w.degree,w.exponent,w.sublinear,w.sound⟩

end UniformResourceWitness

/-- Independent time and state-size exponents, retaining the shared
polynomial factor of the existing uniform contract as data. -/
structure UniformTimeSpaceWitness
    (property : (Nat → Nat → Nat) → (Nat → Nat → Nat) → Prop) where
  coefficient : Nat
  degree : Nat
  timeExponent : Nat → Nat
  spaceExponent : Nat → Nat
  timeSublinear : SublinearExponent timeExponent
  spaceSublinear : SublinearExponent spaceExponent
  sound : property (PolynomialEnvelope.exponential (coefficient,degree) timeExponent)
    (PolynomialEnvelope.exponential (coefficient,degree) spaceExponent)

namespace UniformTimeSpaceWitness

theorem toUniform {property : (Nat → Nat → Nat) → (Nat → Nat → Nat) → Prop}
    (w : UniformTimeSpaceWitness property) : UniformSubexponentialTimeSpace property :=
  ⟨w.coefficient,w.degree,w.timeExponent,w.spaceExponent,w.timeSublinear,w.spaceSublinear,w.sound⟩

end UniformTimeSpaceWitness

/-- The data-valued counterpart of the existing exact run proposition. -/
abbrev ExactTimeSpaceWitness {ι α β : Type} (M : Stepped α β)
    (domain : ι → Prop) (encode : ι → α) (answer : ι → β)
    (variableCount inputBase : ι → Nat) :=
  UniformTimeSpaceWitness fun time space =>
    ∀ x : ι, domain x → RunsWithinTimeSpace M (encode x) (answer x)
      (time (variableCount x) (inputBase x)) (space (variableCount x) (inputBase x))

end GIR.Complexity
