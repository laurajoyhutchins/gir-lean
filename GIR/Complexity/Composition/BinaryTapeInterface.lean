import GIR.Complexity.Composition.ConventionalTuringMachine

/-! Direct binary tape interface. The alphabet has two distinguished nonblank
symbols for ordinary input/output bits. The initial tape is the bit string
in its original order, no bottom marker or external reversal. The reverse
operation is included in the certified standard counter's initialization.
Two extra TM0 transitions install the marker and write the final raw bit.
Control states are restricted to the explicit finite support of the emulator. -/
set_option autoImplicit false

namespace GIR.Complexity.ConventionalTuringMachine
open GIR.Contract.V1 GIR.TapeSimulation
open Turing Turing.TM2to1 Function
open scoped GIR.TapeSimulation.MetaMathlibExt.TM2ToTM0
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The actual finite support of the translated machine. -/
def tapeSupport (P : Program) : Finset (TapeState P) :=
  TM1to0.trStmts (tr P.toFinTM2.m)
    (trSupp P.toFinTM2.m Finset.univ)

theorem tapeSupport_sound (P : Program) :
    TM0.Supports (tapeMachine P) (↑(tapeSupport P) : Set (TapeState P)) :=
  MetaMathlibExt.TM2ToTM0.tr_supports P.toFinTM2.m
    (MetaMathlibExt.TM2ToTM0.supports_univ P.toFinTM2.m)

/-- A genuine finite control type, not merely an ambient type with finite support. -/
abbrev FiniteTapeState (P : Program) := ↥(tapeSupport P)

instance finiteTapeStateInhabited (P : Program) : Inhabited (FiniteTapeState P) :=
  ⟨⟨default, (tapeSupport_sound P).1⟩⟩

private def supportedLabel (P : Program) (q : TapeState P) : FiniteTapeState P := by
  classical
  exact if h : q ∈ tapeSupport P then ⟨q,h⟩ else default

private theorem supportedLabel_val (P : Program) (q : TapeState P)
    (h : q ∈ tapeSupport P) : (supportedLabel P q).val = q := by
  classical
  simp [supportedLabel,h]

/-- The two extra control states start and finish the binary interface. -/
abbrev BinaryTapeState (P : Program) := Option (Option (FiniteTapeState P))

theorem binaryTapeState_finite (P : Program) : Nonempty (Fintype (BinaryTapeState P)) := by
  classical
  exact ⟨inferInstance⟩

/-- A fixed symbol for each input/output bit, distinct from the blank. -/
def rawBit (P : Program) (b : Bool) : TapeAlphabet P :=
  (false, Function.update (fun _ => none) P.toFinTM2.k₀ (some b))

theorem rawBit_injective (P : Program) : Function.Injective (rawBit P) := by
  intro b c h
  have he := congrArg (fun a : TapeAlphabet P => a.2 P.toFinTM2.k₀) h
  change Function.update (fun _ => none) P.toFinTM2.k₀ (some b) P.toFinTM2.k₀ =
    Function.update (fun _ => none) P.toFinTM2.k₀ (some c) P.toFinTM2.k₀ at he
  simpa using he

theorem rawBit_ne_blank (P : Program) (b : Bool) : rawBit P b ≠ default := by
  intro h
  have he := congrArg (fun a : TapeAlphabet P => a.2 P.toFinTM2.k₀) h
  change Function.update (fun _ => none) P.toFinTM2.k₀ (some b) P.toFinTM2.k₀ = none at he
  simp at he

/-- No externally supplied stack order or marker. -/
def rawInput (P : Program) (w : Word) : List (TapeAlphabet P) := w.map (rawBit P)

/-- The actual transition function over a finite control type. The fallback
in supportedLabel is never used along a simulated run. -/
def binaryTapeMachine (P : Program) : TM0.Machine (TapeAlphabet P) (BinaryTapeState P)
  | none, a => some (some (some default), .write (true,a.2))
  | some none, _ => none
  | some (some q), a =>
    match tapeMachine P q.val a with
    | some (q',s) => some (some (some (supportedLabel P q')),s)
    | none => some (some none,.write (rawBit P ((a.2 P.toFinTM2.k₁).getD false)))

private def liftCfg (P : Program) (c : TM0.Cfg (TapeAlphabet P) (TapeState P)) :
    TM0.Cfg (TapeAlphabet P) (BinaryTapeState P) :=
  ⟨some (some (supportedLabel P c.q)),c.Tape⟩

private theorem lift_step (P : Program)
    {c d : TM0.Cfg (TapeAlphabet P) (TapeState P)}
    (hc : c.q ∈ tapeSupport P) (hs : TM0.step (tapeMachine P) c = some d) :
    TM0.step (binaryTapeMachine P) (liftCfg P c) = some (liftCfg P d) := by
  rcases c with ⟨q,T⟩
  change q ∈ tapeSupport P at hc
  have hq := supportedLabel_val P q hc
  cases he : tapeMachine P q T.head with
  | none =>
    simp only [TM0.step,he,Option.map_none] at hs
    contradiction
  | some e =>
    rcases e with ⟨q',s⟩
    cases s <;> simp only [TM0.step,he,Option.map_some,Option.some.injEq] at hs
    all_goals
      subst d
      simp only [liftCfg,TM0.step,binaryTapeMachine,hq,he,Option.map_some]

/-- Finite control restriction preserves each transition, not just evaluation. -/
private theorem lift_run (P : Program) (w : Word) {n : Nat}
    {c : TM0.Cfg (TapeAlphabet P) (TapeState P)}
    (h : (flip bind (TM0.step (tapeMachine P)))^[n]
      (some (TM0.init (tapeInput P w))) = some c) :
    c.q ∈ tapeSupport P ∧
    (flip bind (TM0.step (binaryTapeMachine P)))^[n]
      (some (liftCfg P (TM0.init (tapeInput P w)))) = some (liftCfg P c) := by
  induction n generalizing c with
  | zero =>
    simp only [iterate_zero,id,Option.some.injEq] at h
    subst c
    exact ⟨(tapeSupport_sound P).1,rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply'] at h
    change Option.bind _ (TM0.step (tapeMachine P)) = some c at h
    obtain ⟨d,hd,hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hd',hr⟩ := ih hd
    refine ⟨TM0.step_supports (tapeMachine P) (tapeSupport_sound P) hs hd',?_⟩
    rw [iterate_succ_apply',hr]
    exact lift_step P hd' hs

private theorem mark_head (P : Program) (w : Word) :
    (Tape.mk₁ (rawInput P w)).write (true,(Tape.mk₁ (rawInput P w)).head.2) =
      Tape.mk₁ (tapeInput P w.reverse) := by
  let marked (v : Word) : Tape (TapeAlphabet P) :=
    Tape.mk₁ ((true,(rawInput P v).headI.2) :: (rawInput P v).tail)
  calc
    _ = marked w := by cases w <;> rfl
    _ = marked w.reverse.reverse := congrArg marked (List.reverse_reverse w).symm
    _ = _ := rfl

private theorem lift_init (P : Program) (w : Word) :
    TM0.step (binaryTapeMachine P) (TM0.init (rawInput P w)) =
      some (liftCfg P (TM0.init (tapeInput P w.reverse))) := by
  have hq : supportedLabel P (default : TapeState P) = default := by
    apply Subtype.ext
    exact supportedLabel_val P default (tapeSupport_sound P).1
  change some (⟨some (some default),
    (Tape.mk₁ (rawInput P w)).write (true,(Tape.mk₁ (rawInput P w)).head.2)⟩ :
      TM0.Cfg (TapeAlphabet P) (BinaryTapeState P)) =
    some ⟨some (some (supportedLabel P default)),Tape.mk₁ (tapeInput P w.reverse)⟩
  exact congrArg₂ (fun q t => some (⟨some (some q),t⟩ :
    TM0.Cfg (TapeAlphabet P) (BinaryTapeState P))) hq.symm (mark_head P w)

private theorem lift_finish (P : Program) (b : Bool)
    (c : TM0.Cfg (TapeAlphabet P) (TapeState P))
    (hc : c.q ∈ tapeSupport P)
    (hh : TM0.step (tapeMachine P) c = none)
    (ho : c.Tape = Tape.mk₁ (tapeOutput P [b])) :
    TM0.step (binaryTapeMachine P) (liftCfg P c) =
      some ⟨some none,Tape.mk₁ [rawBit P b]⟩ := by
  rcases c with ⟨q,T⟩
  change q ∈ tapeSupport P at hc
  change T = Tape.mk₁ (tapeOutput P [b]) at ho
  subst T
  have hq := supportedLabel_val P q hc
  cases he : tapeMachine P q (Tape.mk₁ (tapeOutput P [b])).head with
  | some e =>
    simp only [TM0.step,he,Option.map_some] at hh
    contradiction
  | none =>
    have hb : ((Tape.mk₁ (tapeOutput P [b])).head.2 P.toFinTM2.k₁).getD false = b := by
      change (Function.update (fun _ => none) P.toFinTM2.k₁ (some b)
        P.toFinTM2.k₁).getD false = b
      rw [Function.update_self]
      rfl
    simp only [TM0.step,liftCfg,binaryTapeMachine,hq,he,Option.map_some,hb]
    rfl

/-- An actual halted single-tape computation on ordinary binary input,
with one ordinary output bit and no hidden decoding operation. -/
def BinaryTapeHaltsWithin (P : Program) (w : Word) (b : Bool) (T : Nat) : Prop :=
  ∃ c : TM0.Cfg (TapeAlphabet P) (BinaryTapeState P),
    Nonempty (StateTransition.EvalsToInTime (TM0.step (binaryTapeMachine P))
      (TM0.init (rawInput P w)) (some c) T) ∧
    TM0.step (binaryTapeMachine P) c = none ∧
    c.Tape = Tape.mk₁ [rawBit P b]

theorem BinaryTapeHaltsWithin.mono {P : Program} {w : Word} {b : Bool} {T U : Nat}
    (h : BinaryTapeHaltsWithin P w b T) (hTU : T ≤ U) :
    BinaryTapeHaltsWithin P w b U := by
  obtain ⟨c,⟨r⟩,hh,ho⟩ := h
  exact ⟨c,⟨⟨r.toEvalsTo,r.steps_le_m.trans hTU⟩⟩,hh,ho⟩

/-- The complete interface costs exactly two extra transitions. -/
theorem binaryTapeHaltsWithin_of_tapeHaltsWithin (P : Program) (w : Word) (b : Bool) (T : Nat)
    (h : TapeHaltsWithin P w.reverse [b] T) : BinaryTapeHaltsWithin P w b (T+2) := by
  obtain ⟨c,⟨r⟩,hh,ho⟩ := h
  obtain ⟨hc,hr⟩ := lift_run P w.reverse r.evals_in_steps
  let M := TM0.step (binaryTapeMachine P)
  let i : TM0.Cfg (TapeAlphabet P) (BinaryTapeState P) := TM0.init (rawInput P w)
  let j := liftCfg P (TM0.init (tapeInput P w.reverse))
  let k : TM0.Cfg (TapeAlphabet P) (BinaryTapeState P) :=
    ⟨some none,Tape.mk₁ [rawBit P b]⟩
  let r₀ : StateTransition.EvalsToInTime M i (some j) 1 :=
    ⟨⟨1,by exact lift_init P w⟩,le_rfl⟩
  let r₁ : StateTransition.EvalsToInTime M j (some (liftCfg P c)) T :=
    ⟨⟨r.steps,hr⟩,r.steps_le_m⟩
  let r₂ : StateTransition.EvalsToInTime M (liftCfg P c) (some k) 1 :=
    ⟨⟨1,by exact lift_finish P b c hc hh ho⟩,le_rfl⟩
  let r₀₁ := StateTransition.EvalsToInTime.trans M 1 T i j
    (some (liftCfg P c)) r₀ r₁
  let r₀₁₂ := StateTransition.EvalsToInTime.trans M (T+1) 1 i (liftCfg P c)
    (some k) r₀₁ r₂
  refine ⟨k,⟨⟨r₀₁₂.toEvalsTo,r₀₁₂.steps_le_m.trans ?_⟩⟩,rfl,rfl⟩
  omega

/-- The final conventional machine: finite control and alphabet, binary input
in the original Sat3 encoding order, one binary output, one fixed machine
before the rate, actual TM0 steps. -/
theorem exists_binaryTape_decider_all_rates :
    ∃ P : Program,
      Nonempty (Fintype (TapeAlphabet P)) ∧
      Nonempty (Fintype (BinaryTapeState P)) ∧
      Function.Injective (rawBit P) ∧ (∀ b, rawBit P b ≠ default) ∧
      ∀ δ : ℝ, 0 < δ → ∃ A : Nat,
        ∀ n (φ : Sat3.CNF n), Sat3.Is3CNF φ →
          ∃ b : Bool, (b = true ↔ Sat3.Satisfiable φ) ∧
            BinaryTapeHaltsWithin P (Sat3.enc φ) b ⌊(A : ℝ)*(2 : ℝ)^(δ*n)⌋₊ := by
  obtain ⟨P,K,d,H,hΓ,_,hH,hr⟩ := exists_reversed_singleTape_decider
  refine ⟨P,hΓ,binaryTapeState_finite P,rawBit_injective P,rawBit_ne_blank P,?_⟩
  intro δ hδ
  obtain ⟨A,hA⟩ := ETHRate.sublinear_real_bound (K+2) d H hH hδ
  refine ⟨A,?_⟩
  intro n φ hφ
  obtain ⟨b,hb,hRun⟩ := hr n φ hφ
  have h := binaryTapeHaltsWithin_of_tapeHaltsWithin P (Sat3.enc φ) b _ hRun
  refine ⟨b,hb,h.mono (?_ : K*(n+2)^d*2^(H n)+2 ≤ _)⟩
  apply Nat.le_trans _ (hA n)
  let X := (n+2)^d*2^(H n)
  have hX : 1 ≤ X := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  calc
    K*(n+2)^d*2^(H n)+2 = K*X+2 := by dsimp [X]; ring
    _ ≤ K*X+2*X := Nat.add_le_add_left (by omega) _
    _ = (K+2)*(n+2)^d*2^(H n) := by dsimp [X]; ring

/-- A conventional finite deterministic single-tape machine, independent
of the GIR program and the simulator's representation. The input alphabet
has two distinct nonblank symbols; the work alphabet may be larger. -/
structure BinaryTM where
  alphabet : Type
  state : Type
  [alphabetFintype : Fintype alphabet]
  [stateFintype : Fintype state]
  [alphabetInhabited : Inhabited alphabet]
  [stateInhabited : Inhabited state]
  bit : Bool → alphabet
  bit_injective : Function.Injective bit
  bit_ne_blank : ∀ b, bit b ≠ default
  transition : TM0.Machine alphabet state

attribute [instance] BinaryTM.alphabetFintype BinaryTM.stateFintype
  BinaryTM.alphabetInhabited BinaryTM.stateInhabited

/-- The machine starts at the first ordinary input symbol on an otherwise
blank tape and halts with exactly one output symbol under its head. -/
def BinaryTM.HaltsWithin (M : BinaryTM) (w : Word) (b : Bool) (T : Nat) : Prop :=
  ∃ c : TM0.Cfg M.alphabet M.state,
    Nonempty (StateTransition.EvalsToInTime (TM0.step M.transition)
      (TM0.init (w.map M.bit)) (some c) T) ∧
    TM0.step M.transition c = none ∧
    c.Tape = Tape.mk₁ [M.bit b]

/-- Conventional machine existence, with no GIR-specific machine type or
encoding adapter in the statement. The same finite machine is chosen
before every positive real rate. -/
theorem exists_subexponential_decideSAT_singleTape :
    ∃ M : BinaryTM, ∀ δ : ℝ, 0 < δ → ∃ A : Nat,
      ∀ n (φ : Sat3.CNF n), Sat3.Is3CNF φ →
        ∃ b : Bool, (b = true ↔ Sat3.Satisfiable φ) ∧
          M.HaltsWithin (Sat3.enc φ) b ⌊(A : ℝ)*(2 : ℝ)^(δ*n)⌋₊ := by
  obtain ⟨P,⟨hΓ⟩,⟨hQ⟩,hinj,hblank,hr⟩ := exists_binaryTape_decider_all_rates
  let : Fintype (TapeAlphabet P) := hΓ
  let : Fintype (BinaryTapeState P) := hQ
  let M : BinaryTM := {
    alphabet := TapeAlphabet P
    state := BinaryTapeState P
    bit := rawBit P
    bit_injective := hinj
    bit_ne_blank := hblank
    transition := binaryTapeMachine P }
  exact ⟨M,hr⟩

#print axioms exists_subexponential_decideSAT_singleTape

#print axioms binaryTapeHaltsWithin_of_tapeHaltsWithin
#print axioms exists_binaryTape_decider_all_rates

end
end GIR.Complexity.ConventionalTuringMachine
