import GIR.Complexity.Composition.PolyTContractCounter

/-! Native execution of the actual word counter. The budget is a diagnostic
limit on typed steps, not a replacement for the finite-machine time bound. -/
namespace GIR.Complexity.NativeCounter
open Groundwork GIR.Contract.V1 PolyTContractCounter

/-- Return the first observed result and the number of typed transitions.
Inspect the output before charging a transition, including at zero fuel. -/
def runFrom {α β : Type} (M : Stepped α β) :
    Nat → M.σ → Nat → Option (Nat × β)
  | 0, s, steps => (M.out s).map fun b => (steps, b)
  | fuel + 1, s, steps =>
    match M.out s with
    | some b => some (steps, b)
    | none => runFrom M fuel (M.step s) (steps + 1)

theorem runFrom_complete {α β : Type} {M : Stepped α β}
    {S T : Nat} {b : β} {s : M.σ} (h : M.Reaches S b s T) :
    ∀ steps, ∃ k ≤ T, runFrom M T s steps = some (steps + k, b) := by
  induction h with
  | @halt s t ho hs =>
    intro steps
    refine ⟨0, Nat.zero_le _, ?_⟩
    cases t <;> simp [runFrom, ho]
  | @step s t ho hs _ ih =>
    intro steps
    obtain ⟨k, hk, hr⟩ := ih (steps + 1)
    refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
    simpa [runFrom, ho, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

theorem runFrom_sound {α β : Type} {M : Stepped α β}
    {fuel steps k : Nat} {s : M.σ} {b : β}
    (h : runFrom M fuel s steps = some (k, b)) :
    ∃ S, M.Reaches S b s fuel := by
  induction fuel generalizing s steps with
  | zero =>
    cases ho : M.out s with
    | none => simp [runFrom, ho] at h
    | some c =>
      have hb : c = b := by
        simpa [runFrom, ho] using congrArg (Option.map Prod.snd) h
      subst c
      exact ⟨size s, .halt ho le_rfl⟩
  | succ fuel ih =>
    cases ho : M.out s with
    | some c =>
      have hb : c = b := by
        simpa [runFrom, ho] using congrArg (Option.map Prod.snd) h
      subst c
      exact ⟨size s, .halt ho le_rfl⟩
    | none =>
      have hr : runFrom M fuel (M.step s) (steps + 1) = some (k, b) := by
        simpa only [runFrom, ho] using h
      obtain ⟨S, hs⟩ := ih hr
      exact ⟨max (size s) S, .step ho (le_max_left _ _) (hs.mono le_rfl (le_max_right _ _))⟩

/-- Run the exact algorithm used by the acceptance proof. -/
def countFor (F : CNF) (fuel : Nat) : Option (Nat × Nat) :=
  runFrom wordCounter fuel (wordCounter.init (encodeCNF F)) 0

theorem counter_has_run (F : CNF) :
    ∃ T S, wordCounter.Runs (encodeCNF F) T S (cnfCount F) := by
  by_cases hw : width3 F
  · obtain ⟨_, _, _, _, _, _, h⟩ := wordCounter_exact_subexponential_on_width3
    obtain ⟨T, S, hr, _, _⟩ := h F hw
    exact ⟨T, S, hr⟩
  · exact wordCounter_exact_above_width3 F hw

/-- Every returned count is exact; exhaustion is not reported as a count. -/
theorem countFor_exact (F : CNF) {fuel steps b : Nat}
    (h : countFor F fuel = some (steps, b)) : b = cnfCount F := by
  obtain ⟨S, hs⟩ := runFrom_sound h
  obtain ⟨T, U, hr⟩ := counter_has_run F
  have hs' : wordCounter.Runs (encodeCNF F) fuel S b := hs
  exact hs'.unique hr

/-- Some finite diagnostic budget succeeds for every valid encoded CNF. -/
theorem countFor_eventually (F : CNF) :
    ∃ fuel steps, countFor F fuel = some (steps, cnfCount F) := by
  obtain ⟨T, S, hr⟩ := counter_has_run F
  obtain ⟨k, _, hk⟩ := runFrom_complete hr 0
  exact ⟨T, k, by simpa [countFor] using hk⟩

end GIR.Complexity.NativeCounter
