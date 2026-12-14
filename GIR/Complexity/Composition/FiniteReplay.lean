import GIR.Contract.Specification

/-! Bounded diagnostic replay of the frozen finite Boolean-stack semantics.
The budget counts actual TM2 transitions, not typed counter steps.
No reference counting operation is called by this interpreter. -/
namespace GIR.Complexity.FiniteReplay
open GIR.Contract.V1 Turing

abbrev Configuration (P : Program) :=
  TM2.Cfg (fun _ : Fin (P.stackMax + 1) => Bool)
    (Fin (P.labelMax + 1)) (Fin (P.stateMax + 1))

/-- Return an observed halt with its exact transition count. An exhausted
budget is distinct from any output, including the encoding of zero. -/
def runFrom (P : Program) : Nat → Configuration P → Nat → Option (Nat × Word)
  | 0, c, steps =>
    if c.l.isNone then some (steps, c.stk P.outputStack) else none
  | fuel + 1, c, steps =>
    if c.l.isNone then some (steps, c.stk P.outputStack)
    else
      match TM2.step P.m c with
      | none => none
      | some next => runFrom P fuel next (steps + 1)

def run (P : Program) (input : Word) (fuel : Nat) : Option (Nat × Word) :=
  runFrom P fuel (initList P.toFinTM2 input) 0

/-- Every reported result is an actual halt after the reported number of transitions. -/
theorem runFrom_sound (P : Program) {fuel steps k : Nat} {c : Configuration P}
    {output : Word} (h : runFrom P fuel c steps = some (k, output)) :
    ∃ d ≤ fuel, ∃ final : Configuration P,
      k = steps + d ∧
      (flip bind (TM2.step P.m))^[d] (some c) = some final ∧
      final.l = none ∧ final.stk P.outputStack = output := by
  induction fuel generalizing c steps with
  | zero =>
    cases hl : c.l with
    | none =>
      simp [runFrom, hl] at h
      exact ⟨0, le_rfl, c, by omega, rfl, hl, h.2⟩
    | some l => simp [runFrom, hl] at h
  | succ fuel ih =>
    cases hl : c.l with
    | none =>
      simp [runFrom, hl] at h
      exact ⟨0, Nat.zero_le _, c, by omega, rfl, hl, h.2⟩
    | some l =>
      cases hs : TM2.step P.m c with
      | none => simp [runFrom, hl, hs] at h
      | some next =>
        have hr : runFrom P fuel next (steps + 1) = some (k, output) := by
          simpa [runFrom, hl, hs] using h
        obtain ⟨d, hd, final, hk, he, hf, ho⟩ := ih hr
        refine ⟨d+1, Nat.succ_le_succ hd, final, by omega, ?_, hf, ho⟩
        rw [Function.iterate_succ_apply]
        change (flip bind (TM2.step P.m))^[d] (TM2.step P.m c) = some final
        rw [hs]
        exact he

private theorem iterate_none (P : Program) (d : Nat) :
    (flip bind (TM2.step P.m))^[d] none = none := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Any actual halted configuration is observed at precisely its transition count. -/
theorem runFrom_complete (P : Program) {d : Nat} {c final : Configuration P}
    (he : (flip bind (TM2.step P.m))^[d] (some c) = some final)
    (hl : final.l = none) {fuel : Nat} (hf : d ≤ fuel) (steps : Nat) :
    runFrom P fuel c steps = some (steps + d, final.stk P.outputStack) := by
  induction d generalizing c fuel steps with
  | zero =>
    have hc : c = final := Option.some.inj he
    subst c
    cases fuel <;> simp [runFrom, hl]
  | succ d ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Function.iterate_succ_apply] at he
      change (flip bind (TM2.step P.m))^[d] (TM2.step P.m c) = some final at he
      cases hs : TM2.step P.m c with
      | none => rw [hs, iterate_none] at he; contradiction
      | some next =>
        rw [hs] at he
        have hc : c.l.isNone = false := by
          cases c with
          | mk l var stk =>
            cases l <;> simp [TM2.step] at hs ⊢
        simpa [runFrom, hc, hs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih he (Nat.le_of_succ_le_succ hf) (steps + 1)

/-- A certified canonical halt is found within the certified TM2 budget. -/
theorem run_complete (P : Program) {input output : Word} {fuel : Nat}
    (h : HaltsWithin P input output fuel) :
    ∃ k ≤ fuel, run P input fuel = some (k, output) := by
  obtain ⟨h⟩ := h
  refine ⟨h.steps, h.steps_le_m, ?_⟩
  have he := h.evals_in_steps
  change (flip bind (TM2.step P.m))^[h.steps] (some (initList P.toFinTM2 input)) =
    some (haltList P.toFinTM2 output) at he
  have hout : (haltList P.toFinTM2 output).stk P.outputStack = output := by
    change (haltList P.toFinTM2 output).stk P.toFinTM2.k₁ = output
    simp only [haltList]
    split
    · rfl
    · contradiction
  simpa only [run, Nat.zero_add, hout] using
    runFrom_complete P he rfl h.steps_le_m 0

/-- An accepted finite program eventually produces the exact canonical count. -/
theorem count_eventually (P : Program) (h : Accepts P) (F : CNF) :
    ∃ fuel k, k ≤ fuel ∧ run P (encodeCNF F) fuel = some (k, encodeAnswer (cnfCount F)) := by
  obtain ⟨fuel, hf⟩ := h.1 F trivial
  obtain ⟨k, hk, hr⟩ := run_complete P hf
  exact ⟨fuel, k, hk, hr⟩

/-- A returned count cannot differ from the accepted program's certified output. -/
theorem count_exact (P : Program) (h : Accepts P) (F : CNF) {fuel k : Nat} {output : Word}
    (hr : run P (encodeCNF F) fuel = some (k, output)) :
    output = encodeAnswer (cnfCount F) := by
  obtain ⟨d, hd, final, hk, he, hl, ho⟩ := runFrom_sound P hr
  obtain ⟨certFuel, hc⟩ := h.1 F trivial
  let budget := max fuel certFuel
  have h₁ := runFrom_complete P he hl (hd.trans (le_max_left fuel certFuel)) 0
  obtain ⟨cert⟩ := hc
  have hc' : HaltsWithin P (encodeCNF F) (encodeAnswer (cnfCount F)) budget :=
    ⟨{ toEvalsTo := cert.toEvalsTo,
       steps_le_m := cert.steps_le_m.trans (le_max_right fuel certFuel) }⟩
  obtain ⟨j, _, h₂⟩ := run_complete P hc'
  have h₁' : run P (encodeCNF F) budget = some (k, output) := by
    simpa only [run, hk, ho] using h₁
  rw [h₁'] at h₂
  exact congrArg Prod.snd (Option.some.inj h₂)

/-- The identical uniform bound applies to the diagnostic replay's TM2 step budget. -/
theorem count_uniform (P : Program) (h : Accepts P) :
    ∀ p q : Nat, 0 < p → 0 < q →
      ∃ C d : Nat, 0 < C ∧ ∀ F : CNF, width3 F →
        ∃ k ≤ C * ((encodeCNF F).length + 1)^d * 2^((p * F.n + q - 1) / q),
          run P (encodeCNF F)
            (C * ((encodeCNF F).length + 1)^d * 2^((p * F.n + q - 1) / q)) =
              some (k, encodeAnswer (cnfCount F)) := by
  intro p q hp hq
  obtain ⟨C, d, hC, hu⟩ := h.2 p q hp hq
  exact ⟨C, d, hC, fun F hw => run_complete P (hu F hw)⟩

#print axioms runFrom_sound
#print axioms runFrom_complete
#print axioms run_complete
#print axioms count_eventually
#print axioms count_exact
#print axioms count_uniform
end GIR.Complexity.FiniteReplay

