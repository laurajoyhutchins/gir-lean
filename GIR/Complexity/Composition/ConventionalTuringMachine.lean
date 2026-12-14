import GIR.Complexity.Representation.TapeSimulation
import GIR.Complexity.Composition.PolyTFinalTheorem

/-! Timed single-tape correspondence for the frozen GIR counting contract.
The TM0 witness is the actual Mathlib translation; no abstract cost or
computability oracle is introduced. The translated input and output retain
the finite track alphabet and explicit bottom marker of Mathlib's encoding. -/

set_option autoImplicit false

namespace GIR.Complexity.ConventionalTuringMachine

open GIR.Contract.V1 GIR.Complexity.PolyTFinalTheorem
open GIR.TapeSimulation
open Turing Turing.TM2to1 Function
open scoped GIR.TapeSimulation.MetaMathlibExt.TM2ToTM0

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The finite track alphabet of the conventional single-tape machine. -/
abbrev TapeAlphabet (P : Program) := Γ' P.toFinTM2.K P.toFinTM2.Γ

/-- Mathlib's ambient TM0 state type. The finite support is proved below. -/
abbrev TapeState (P : Program) := TM1to0.Λ' (tr P.toFinTM2.m)

/-- A move-or-write single-tape machine, with a distinguished halt. -/
abbrev tapeMachine (P : Program) : TM0.Machine (TapeAlphabet P) (TapeState P) :=
  MetaMathlibExt.TM2ToTM0.tr P.toFinTM2.m

/-- The explicit tape encoding, not an arbitrary encoding function. -/
def tapeInput (P : Program) (w : Word) : List (TapeAlphabet P) :=
  trInit P.toFinTM2.k₀ w

/-- The exact output tape with only the output track populated. -/
def tapeOutput (P : Program) (w : Word) : List (TapeAlphabet P) :=
  trInit P.toFinTM2.k₁ w

theorem tapeInput_length_le (P : Program) (w : Word) :
    (tapeInput P w).length ≤ w.length + 1 := by
  simp only [tapeInput, trInit, List.length_cons, List.length_tail,
    List.length_map, List.length_reverse]
  omega

/-- No unbounded tape alphabet is involved. -/
theorem tapeAlphabet_finite (P : Program) : Nonempty (Fintype (TapeAlphabet P)) := by
  change Nonempty (Fintype (Γ' (Fin (P.stackMax + 1)) (fun _ => Bool)))
  exact ⟨inferInstance⟩

/-- All reachable control states belong to a single finite set containing
the initial state and closed under all symbol transitions. -/
theorem tapeMachine_finite_support (P : Program) :
    ∃ S : Finset (TapeState P), TM0.Supports (tapeMachine P) (↑S : Set (TapeState P)) :=
  ⟨_, MetaMathlibExt.TM2ToTM0.tr_supports P.toFinTM2.m
    (MetaMathlibExt.TM2ToTM0.supports_univ P.toFinTM2.m)⟩

/-- A successful run of the actual TM0 step function, halted with the
canonical output tape, including its head position and empty other tracks. -/
def TapeHaltsWithin (P : Program) (input output : Word) (bound : Nat) : Prop :=
  ∃ c : TM0.Cfg (TapeAlphabet P) (TapeState P),
    Nonempty (StateTransition.EvalsToInTime (TM0.step (tapeMachine P))
      (TM0.init (tapeInput P input)) (some c) bound) ∧
    TM0.step (tapeMachine P) c = none ∧
    c.Tape = Tape.mk₁ (tapeOutput P output)

theorem TapeHaltsWithin.mono {P : Program} {input output : Word} {a b : Nat}
    (h : TapeHaltsWithin P input output a) (hab : a ≤ b) :
    TapeHaltsWithin P input output b := by
  obtain ⟨c, ⟨r⟩, hh, ho⟩ := h
  exact ⟨c, ⟨⟨r.toEvalsTo, r.steps_le_m.trans hab⟩⟩, hh, ho⟩

/-- Relate the counted path used by the emulator to Mathlib's iterated
transition function. -/
private theorem path_iter {α : Type} {f : α → Option α} {a b : α} {n : Nat}
    (h : GIR.TapeSimulation.Relation.RelatesInSteps (fun x y => y ∈ f x) a b n) :
    (flip bind f)^[n] (some a) = some b := by
  induction h with
  | refl => rfl
  | tail _ _ _ _ hstep ih =>
    rw [Function.iterate_succ_apply', ih]
    exact hstep

/-- A trackwise representation determines its tape uniquely, independently
of the intermediate control state and local variable. -/
private theorem tape_eq_of_stack_eq {tm : FinTM2}
    {c d : tm.Cfg}
    {c₁ d₁ : TM1.Cfg (Γ' tm.K tm.Γ) (Λ' tm.K tm.Γ tm.Λ tm.σ) tm.σ}
    (hc : TrCfg c c₁) (hd : TrCfg d d₁) (h : c.stk = d.stk) :
    c₁.Tape = d₁.Tape := by
  cases hc with
  | mk L hL =>
    cases hd with
    | mk R hR =>
      have he : L = R := by
        apply ListBlank.ext
        intro i
        funext k
        have hk : L.map (proj k) = R.map (proj k) := by
          rw [hL k, hR k, congrFun h k]
        rw [← proj_map_nth, ← proj_map_nth, hk]
      subst R
      rfl

/-- Exact transfer of a GIR stack-machine run to a halted TM0 run with
the explicit quadratic simulation budget. -/
theorem tapeHaltsWithin_of_haltsWithin (P : Program) (x y : Word) (T : Nat)
    (h : HaltsWithin P x y T) :
    TapeHaltsWithin P x y
      (Cslib.Turing.TM2Time.emulationConstant P.toFinTM2 * T *
        (x.length + Cslib.Turing.TM2Time.emulationConstant P.toFinTM2 * T + 1)) := by
  obtain ⟨run⟩ := h
  let tm := P.toFinTM2
  change StateTransition.EvalsToInTime tm.step (initList tm x)
    (some (haltList tm y)) T at run
  obtain ⟨c₁, n, hc₁, hr, hh, hn⟩ :=
    Cslib.Turing.TM2Time.exists_tm0_halt_of_tm2_halt tm x
      run.evals_in_steps (show tm.step (haltList tm y) = none by rfl)
  let A := Cslib.Turing.TM2Time.emulationConstant tm
  have ht : A * run.steps ≤ A * T := Nat.mul_le_mul_left A run.steps_le_m
  have hb : A * run.steps * (x.length + A * run.steps + 1) ≤
      A * T * (x.length + A * T + 1) :=
    Nat.mul_le_mul ht (by omega)
  refine ⟨TM1to0.trCfg (tr tm.m) c₁, ⟨⟨⟨n, path_iter hr⟩, hn.trans hb⟩⟩, hh, ?_⟩
  have hinit := trCfg_init (Λ := tm.Λ) (σ := tm.σ) tm.k₁ y
  have hstk : (haltList tm y).stk = (TM2.init (Λ := tm.Λ) (σ := tm.σ) tm.k₁ y).stk := by
    funext k
    by_cases hk : k = tm.k₁
    · subst k
      simp [haltList, TM2.init]
    · simp [haltList, TM2.init, hk]
  exact tape_eq_of_stack_eq hc₁ hinit hstk

/-- Algebraic envelope for the fixed quadratic simulation. -/
private theorem simulation_budget_le (A T L : Nat) :
    A*T*(L+A*T+1) ≤ A*(A+1)*(T+1)*(L+T+1) := by
  have hL : L+A*T+1 ≤ (A+1)*(L+T+1) := by
    calc
      _ ≤ (L+A*T+1) + (A*L+A+T) := Nat.le_add_right _ _
      _ = _ := by ring
  calc
    _ ≤ A*(T+1)*((A+1)*(L+T+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A (by omega)) hL
    _ = _ := by ring

def TapeExactOn (P : Program) (domain : CNF → Prop) : Prop :=
  ∀ F : CNF, domain F → ∃ t,
    TapeHaltsWithin P (encodeCNF F) (encodeAnswer (cnfCount F)) t

def TapeUniformOn (P : Program) (domain : CNF → Prop) : Prop :=
  ∀ p q : Nat, 0 < p → 0 < q → ∃ C d : Nat, 0 < C ∧ ∀ F : CNF, domain F →
    TapeHaltsWithin P (encodeCNF F) (encodeAnswer (cnfCount F))
      (C * ((encodeCNF F).length + 1)^d * 2^((p*F.n+q-1)/q))

/-- The very same chosen GIR machine, now on a conventional single tape.
The simulation is chosen before the rational rate. -/
theorem theMachine_tape_accepts :
    TapeExactOn theMachine (fun _ => True) ∧ TapeUniformOn theMachine width3 := by
  constructor
  · intro F _
    obtain ⟨T, hT⟩ := theMachine_accepts.1 F trivial
    exact ⟨_, tapeHaltsWithin_of_haltsWithin theMachine _ _ T hT⟩
  · intro p q hp hq
    obtain ⟨K,d,a,c,H,G,hH,hG,hwidth⟩ := theMachine_split_time_envelope
    let B := a*(K+1)^(c+1)
    let D := (d+1)*(c+1)
    let E := fun n => H n+c*G n
    let A := Cslib.Turing.TM2Time.emulationConstant theMachine.toFinTM2
    have hE : SublinearExponent E := sublinearExponent_add hH (sublinearExponent_mul c hG)
    have hEE : SublinearExponent (fun n => E n+1*E n) :=
      sublinearExponent_add hE (sublinearExponent_mul 1 hE)
    obtain ⟨C,hC,hEnvelope⟩ := sublinearEnvelope_rational
      ((A*(A+1))*(B+1)^(1+1)) ((D+1)*(1+1)) hEE p q hp hq
    refine ⟨C,(D+1)*(1+1),hC,?_⟩
    intro F hw
    let L := (encodeCNF F).length
    let T := B*(F.n+L+3)^D*2^(E F.n)
    have hRun : HaltsWithin theMachine (encodeCNF F) (encodeAnswer (cnfCount F)) T :=
      hwidth F hw
    have h := tapeHaltsWithin_of_haltsWithin theMachine _ _ T hRun
    have hBudget := PolyTUniformHost.host_cost_le B D (A*(A+1)) 1 F.n L T T
      (E F.n) (E F.n) le_rfl le_rfl
    have hAmbient : F.n ≤ L := by
      simp only [L, encodeCNF, unary, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil]
      omega
    exact h.mono ((simulation_budget_le A T L).trans
      (hBudget.trans (hEnvelope F.n L hAmbient)))

/-- Exact counting on a supported finite-alphabet single-tape machine,
with uniform subexponential time on every width-three CNF. -/
theorem exists_subexponential_countSAT_singleTape :
    ∃ P : Program,
      Nonempty (Fintype (TapeAlphabet P)) ∧
      (∃ S : Finset (TapeState P), TM0.Supports (tapeMachine P) (↑S : Set (TapeState P))) ∧
      TapeExactOn P (fun _ => True) ∧ TapeUniformOn P width3 :=
  ⟨theMachine, tapeAlphabet_finite theMachine, tapeMachine_finite_support theMachine,
    theMachine_tape_accepts⟩

#print axioms tapeHaltsWithin_of_haltsWithin
#print axioms exists_subexponential_countSAT_singleTape

end

end GIR.Complexity.ConventionalTuringMachine
