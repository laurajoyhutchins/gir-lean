import GIR.Complexity.Asymptotics.UniformGrowth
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
    property (fun n inputBase => K * inputBase^d * 2^(H n))

/-- An actual successful run, with its step count and all reachable state
sizes bounded by the same resource allowance. -/
abbrev RunsWithin {α β : Type} (M : Stepped α β)
    (input : α) (output : β) (bound : Nat) : Prop :=
  ∃ steps stateSize : Nat,
    M.Runs input steps stateSize output ∧
    steps ≤ bound ∧ stateSize ≤ bound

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
theorem runsWithin_iff_runs {α β : Type} {M : Stepped α β}
    {input : α} {output : β} {bound : Nat} :
    RunsWithin M input output bound ↔ M.Runs input bound bound output := by
  constructor
  · rintro ⟨T, S, hRun, hT, hS⟩
    exact hRun.mono hT hS
  · intro h
    exact ⟨bound, bound, h, le_rfl, le_rfl⟩

/-- Independent uniform sublinear exponents for time and reachable-state space.
The polynomial factor remains shared. -/
abbrev UniformSubexponentialTimeSpace
    (property : (Nat → Nat → Nat) → (Nat → Nat → Nat) → Prop) : Prop :=
  ∃ K d : Nat, ∃ H G : Nat → Nat,
    SublinearExponent H ∧ SublinearExponent G ∧
    property (fun n inputBase => K * inputBase^d * 2^(H n))
      (fun n inputBase => K * inputBase^d * 2^(G n))

abbrev ExactSubexponentialTimeSpaceOn {ι α β : Type} (M : Stepped α β)
    (domain : ι → Prop) (encode : ι → α) (answer : ι → β)
    (variableCount inputBase : ι → Nat) : Prop :=
  UniformSubexponentialTimeSpace fun time space =>
    ∀ x : ι, domain x → ∃ T S : Nat,
      M.Runs (encode x) T S (answer x) ∧
      T ≤ time (variableCount x) (inputBase x) ∧
      S ≤ space (variableCount x) (inputBase x)

/-- Preserve the symbolic shape of the actual resource witness through
composition. Erasing the shape recovers the ordinary resource interface. -/
abbrev UniformSubexponentialResourcesWith
    (shape : (Nat → Nat) → Prop)
    (property : (Nat → Nat → Nat) → Prop) : Prop :=
  ∃ K d : Nat, ∃ H : Nat → Nat,
    SublinearExponent H ∧ shape H ∧
    property (fun n inputBase => K * inputBase^d * 2^(H n))

abbrev UniformSubexponentialTimeSpaceWith
    (shape : (Nat → Nat) → (Nat → Nat) → Prop)
    (property : (Nat → Nat → Nat) → (Nat → Nat → Nat) → Prop) : Prop :=
  ∃ K d : Nat, ∃ H G : Nat → Nat,
    SublinearExponent H ∧ SublinearExponent G ∧ shape H G ∧
    property (fun n inputBase => K * inputBase^d * 2^(H n))
      (fun n inputBase => K * inputBase^d * 2^(G n))

abbrev ExactSubexponentialTimeSpaceOnWith {ι α β : Type}
    (shape : (Nat → Nat) → (Nat → Nat) → Prop) (M : Stepped α β)
    (domain : ι → Prop) (encode : ι → α) (answer : ι → β)
    (variableCount inputBase : ι → Nat) : Prop :=
  UniformSubexponentialTimeSpaceWith shape fun time space =>
    ∀ x : ι, domain x → ∃ T S : Nat,
      M.Runs (encode x) T S (answer x) ∧
      T ≤ time (variableCount x) (inputBase x) ∧
      S ≤ space (variableCount x) (inputBase x)

end GIR.Complexity
