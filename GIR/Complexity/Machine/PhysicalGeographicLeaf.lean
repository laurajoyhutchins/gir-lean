import GIR.Complexity.Machine.ScheduledCountOutput

/-! The producer output is the actual consumer input port. The consumer
has independent registers and scratch, and its two zero buckets are
written by physical instructions. No serialization or stream copying is
performed between the two commands. The only remaining producer
hypothesis is a real Eval trace yielding the scheduled stream. -/
namespace GIR.Complexity.PhysicalGeographicLeaf
open GIR.Counting GIR.Geography GIR.Scheme GIR.Algebra GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open ScheduledBatchMass

abbrev Data := State 299 237
abbrev Code := Cmd 299 237

def producerRegs : Fin 280 → Fin 299 := Fin.castAdd 19
def producerStacks : Fin 224 → Fin 237 := Fin.castAdd 13
def consumerRegs (i : Fin 19) : Fin 299 := ⟨280+i.val,by omega⟩
def consumerStacks : Fin 14 → Fin 237 :=
  ![224,225,226,227,228,229,230,231,232,233,234,235,56,236]

theorem producerRegs_inj : Function.Injective producerRegs := Fin.castAdd_injective 280 19
theorem producerStacks_inj : Function.Injective producerStacks := Fin.castAdd_injective 224 13
theorem consumerRegs_inj : Function.Injective consumerRegs := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change 280+i.val = 280+j.val at hh
  omega
theorem consumerStacks_inj : Function.Injective consumerStacks := by decide

def producerView (d : Data) := projectState producerRegs producerStacks d
def consumerView (d : Data) := projectState consumerRegs consumerStacks d

/-- A fixed register reset, at all nineteen consumer registers. -/
def clearRegs : List (Fin 19) → Cmd 19 14
  | [] => .base .skip
  | i::is => .seq (.base (.atom (.set i false))) (clearRegs is)

def clearedRegs : List (Fin 19) → State 19 14 → State 19 14
  | [],d => d
  | i::is,d => clearedRegs is ((StructuredProgram.Atom.set i false).eval d)

theorem clearRegs_eval (is : List (Fin 19)) (d : State 19 14) :
    Eval (clearRegs is) is.length d (clearedRegs is d) := by
  induction is generalizing d with
  | nil => exact .base (.skip _)
  | cons i is ih =>
    have h : Eval (.base (.atom (.set i false))) 1 d
        ((StructuredProgram.Atom.set i false).eval d) := .base (.atom _ _)
    have he := h.seq (ih ((StructuredProgram.Atom.set i false).eval d))
    rw [show (i::is).length = 1+is.length by simp [Nat.add_comm]]
    exact he

theorem clearedRegs_regs (is : List (Fin 19)) (d : State 19 14) (i : Fin 19) :
    (clearedRegs is d).regs i = if i ∈ is then false else d.regs i := by
  induction is generalizing d with
  | nil => simp [clearedRegs]
  | cons j js ih =>
    rw [clearedRegs,ih]
    by_cases hj : i = j
    · subst i
      simp [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr]
    · simp [hj,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr]

theorem clearedRegs_stacks (is : List (Fin 19)) (d : State 19 14) :
    (clearedRegs is d).stacks = d.stacks := by
  induction is generalizing d with
  | nil => rfl
  | cons j js ih =>
    rw [clearedRegs,ih]
    rfl

def seedLocal : Cmd 19 14 :=
  .seq (clearRegs (List.finRange 19))
    (.seq (.base (.atom (.push 7 0))) (.base (.atom (.push 8 0))))

/-- Input cap must be produced by the preceding preparation. Stream
and cap are retained, the two canonical zero buckets are built by the
two actual push instructions, and all consumer flags are reset. -/
theorem seedLocal_eval (a b g n : Nat) (f : GIR.CNF.Formula)
    (d : State 19 14)
    (hcap : d.stacks 5 = binaryNat (scheduledCap a b g n))
    (hstream : d.stacks 12 = ScheduledStreamInput.source a b g n f)
    (hs : ∀ i, i ≠ 5 → i ≠ 12 → d.stacks i = []) :
    Eval seedLocal 21 d (ScheduledStreamInput.initial a b g n f) := by
  let x := clearedRegs (List.finRange 19) d
  let y := (StructuredProgram.Atom.push (7 : Fin 14) (0 : Fin 19)).eval x
  let z := (StructuredProgram.Atom.push (8 : Fin 14) (0 : Fin 19)).eval y
  have hx := clearRegs_eval (List.finRange 19) d
  have hr (i : Fin 19) : x.regs i = false := by
    rw [clearedRegs_regs]
    simp
  have hxs : x.stacks = d.stacks := clearedRegs_stacks _ _
  have hy : Eval (.base (.atom (.push (7 : Fin 14) (0 : Fin 19)))) 1 x y :=
    .base (.atom _ _)
  have hz : Eval (.base (.atom (.push (8 : Fin 14) (0 : Fin 19)))) 1 y z :=
    .base (.atom _ _)
  have hstate : z = ScheduledStreamInput.initial a b g n f := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      change z.regs i = false
      exact hr i
    · funext i
      fin_cases i <;>
        simp [z,y,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg,execInstr,hr,hxs,
          ScheduledStreamInput.initial,ScheduledStreamInput.base,hcap,hstream,
          ScheduledStreamInput.base_zero,hs,binaryNat]
  rw [← hstate]
  exact hx.seq (hy.seq hz)

/-- Deliberate single-port overlap, with all other consumer stacks
and every consumer register outside the producer's physical allocation. -/
theorem streamAlias : consumerStacks 12 = producerStacks 56 := by decide
theorem consumerStackOutside (i : Fin 14) (hi : i ≠ 12) :
    ∀ j : Fin 224, producerStacks j ≠ consumerStacks i := by
  intro j h
  have hj : (producerStacks j).val < 224 := j.isLt
  have hc : 224 ≤ (consumerStacks i).val := by fin_cases i <;> (try contradiction) <;> decide
  rw [h] at hj
  omega
theorem consumerRegisterOutside (i : Fin 19) :
    ∀ j : Fin 280, producerRegs j ≠ consumerRegs i := by
  intro j h
  have hj : (producerRegs j).val < 280 := j.isLt
  rw [h] at hj
  change 280+i.val < 280 at hj
  omega

def command (producer : Cmd 280 224) : Code :=
  .seq (liftCommand producer 0 56 producerRegs producerStacks)
    (.seq (liftCommand seedLocal 12 4 consumerRegs consumerStacks)
      (liftCommand ScheduledCountOutput.command 12 4 consumerRegs consumerStacks))

def program (producer : Cmd 280 224) := compiled (command producer) 0 228

/-- The consumer cap is a prepared physical input; the stream is *not*.
The producer execution supplies it at the exact shared port. The rest
of the consumer frame is initially empty. All measured lift returns
and consumer initialization instructions are included. -/
theorem command_eval (producer : Cmd 280 224)
    (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (d : Data) (t : Nat) (out : State 280 224)
    (hp : Eval producer t (producerView d) out)
    (hout : out.stacks 56 = ScheduledStreamInput.source a b g n f)
    (hcap : (consumerView d).stacks 5 = binaryNat (scheduledCap a b g n))
    (hscratch : ∀ i, i ≠ 5 → i ≠ 12 → (consumerView d).stacks i = []) :
    ∃ u e, Eval (command producer) u d e ∧
      u ≤ t+ScheduledStreamInput.timeBound a b g n f+
        234*scheduledBucketExponent a b g n f+388 ∧
      e.stacks 228 = binaryNat (GIR.CNF.modelCount n f) := by
  let m := embedState producerRegs producerStacks d out
  have hprod := eval_liftCommand_from_state producer 0 56 producerRegs producerStacks
    d producerRegs_inj producerStacks_inj hp
  have hf (i : Fin 14) (hi : i ≠ 12) :
      (consumerView m).stacks i = (consumerView d).stacks i := by
    change m.stacks (consumerStacks i) = d.stacks (consumerStacks i)
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact consumerStackOutside i hi j hj
  have hstream : (consumerView m).stacks 12 = ScheduledStreamInput.source a b g n f := by
    change m.stacks (consumerStacks 12) = _
    rw [streamAlias]
    exact (embedState_stack producerRegs producerStacks d out producerStacks_inj 56).trans hout
  have hseed := seedLocal_eval a b g n f (consumerView m)
    ((hf 5 (by decide)).trans hcap) hstream
    (fun i h5 h12 => (hf i h12).trans (hscratch i h5 h12))
  let seeded := embedState consumerRegs consumerStacks m (ScheduledStreamInput.initial a b g n f)
  have hseedLift := eval_liftCommand_from_state seedLocal 12 4 consumerRegs consumerStacks
    m consumerRegs_inj consumerStacks_inj hseed
  have hview : consumerView seeded = ScheduledStreamInput.initial a b g n f := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      exact embedState_register consumerRegs consumerStacks m _ consumerRegs_inj i
    · funext i
      exact embedState_stack consumerRegs consumerStacks m _ consumerStacks_inj i
  obtain ⟨v,z,hvEval,hvCost,hz⟩ := ScheduledCountOutput.command_eval a b g n f ha hab hg hv
  rw [← hview] at hvEval
  let e := embedState consumerRegs consumerStacks seeded z
  have hcons := eval_liftCommand_from_state ScheduledCountOutput.command 12 4
    consumerRegs consumerStacks seeded consumerRegs_inj consumerStacks_inj hvEval
  refine ⟨(t+1)+(22+(v+1)),e,hprod.seq (hseedLift.seq hcons),by omega,?_⟩
  exact (embedState_stack consumerRegs consumerStacks seeded z consumerStacks_inj 4).trans hz

/-- The actual compiled leaf halts with the exact canonical count.
Every intermediate configuration is charged to the initial physical
stack volume plus the actual measured trace length. -/
theorem execution (producer : Cmd 280 224)
    (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (d : Data) (t : Nat) (out : State 280 224)
    (hp : Eval producer t (producerView d) out)
    (hout : out.stacks 56 = ScheduledStreamInput.source a b g n f)
    (hcap : (consumerView d).stacks 5 = binaryNat (scheduledCap a b g n))
    (hscratch : ∀ i, i ≠ 5 → i ≠ 12 → (consumerView d).stacks i = []) :
    ∃ (u : Nat) (e : Data), Trace (program producer) u
        (d.withPC (some (program producer).entry)) (e.withPC none) ∧
      u ≤ t+ScheduledStreamInput.timeBound a b g n f+
        234*scheduledBucketExponent a b g n f+389 ∧
      e.stacks 228 = binaryNat (GIR.CNF.modelCount n f) ∧
      ∀ j c, j ≤ u → Trace (program producer) j
        (d.withPC (some (program producer).entry)) c →
        dataBits c ≤ stackBits d.stacks+t+ScheduledStreamInput.timeBound a b g n f+
          234*scheduledBucketExponent a b g n f+389 := by
  obtain ⟨u,e,he,hu,hcount⟩ :=
    command_eval producer a b g n f ha hab hg hv d t out hp hout hcap hscratch
  refine ⟨u+1,e,compiled_halt_trace he 0 228,by omega,hcount,?_⟩
  intro j c hj htrace
  have hs := trace_dataBits (program producer) htrace
  change dataBits c ≤ stackBits d.stacks+j at hs
  omega

#print axioms execution

#print axioms clearRegs_eval
#print axioms seedLocal_eval
#print axioms streamAlias
#print axioms consumerStackOutside
#print axioms command_eval
end GIR.Complexity.PhysicalGeographicLeaf
