import GIR.Complexity.Machine.BinomialMachineReset
import GIR.Complexity.Machine.BinomialCounterAdvance
import OAI.Algorithms.SubexponentialSAT.ProgramFrames

/-! The verified arithmetic update and operand advance form a single fixed
callback. A unary fuel stack controls how many times the callback runs.
The initial coefficient, factor, sum, divisor and fuel are preloaded. -/
namespace GIR.Complexity.BinomialCountedLoop
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls BinaryArithmetic GIR.RobustRetrieval
open BinomialMachineStep (state)
set_option maxHeartbeats 400000

abbrev Core := StructuredProgram.State 8 15
abbrev Data := StructuredProgram.State 8 16
abbrev Code := Cmd 8 16

def stepCommand : Cmd 8 15 :=
  .seq BinomialMachineStep.updateCommand BinomialCounterAdvance.advance

def stepCost (n : Nat) : Nat := 2300*(n+2)^2+8*(n+1)+10

/-- Reestablish the complete operand and width invariant after advancing
both counters. No register invariant is needed at the callback boundary. -/
theorem step_eval (regs : Fin 8 → Bool) (n j : Nat) (c f a : List Bool)
    (hj : j < n) (hc : BinomialWord.valid n j ⟨c,a⟩)
    (hf : toNat f = n-j) (hfw : f.length ≤ n+1) :
    ∃ t rf c' f' a', t ≤ stepCost n ∧
      Eval stepCommand t (state regs c f a (j+1) [] [] [] [])
        (state rf c' f' a' (j+2) [] [] [] []) ∧
      BinomialWord.valid n (j+1) ⟨c',a'⟩ ∧
      toNat f' = n-(j+1) ∧ f'.length ≤ n+1 := by
  obtain ⟨t,rs,c',a',ht,he,hv⟩ :=
    BinomialMachineStep.updateCommand_eval regs n j c f a hj hc hf hfw
  let d := state rs c' f a' (j+1) [] [] [] []
  have hfactor : CounterPrograms.value (d.stacks 1) = n-j := by
    rw [CounterPrograms.value_eq_toNat]; exact hf
  obtain ⟨u,e,hu,ha,hf',hw,hy,hs,hframe⟩ :=
    BinomialCounterAdvance.advance_eval d n j hj hfactor rfl rfl
  let f' := e.stacks 1
  have hend : e = state e.regs c' f' a' (j+2) [] [] [] [] := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext i
      fin_cases i <;> first | exact hy | exact hs | rfl |
        exact hframe _ (by decide) (by decide) (by decide)
  have hfw' : f'.length ≤ n+1 := by rw [show f'.length = f.length from hw]; exact hfw
  rw [hend] at ha
  refine ⟨t+u,e.regs,c',f',a',?_,.seq he ha,hv,?_,hfw'⟩
  · change u ≤ 8*f.length+10 at hu
    unfold stepCost
    omega
  · rw [← CounterPrograms.value_eq_toNat]; exact hf'

def stepProgram := StructuredCalls.compiled stepCommand 1 2

def ports (i : Fin 15) : Fin 16 := ⟨i.val,by omega⟩
theorem ports_injective : Function.Injective ports := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 16 => x.val) h)

def frame (d : Core) (fuel : List Bool) : Data :=
  ⟨d.regs,fun i => if h : i.val < 15 then d.stacks ⟨i.val,h⟩ else fuel⟩

@[simp] theorem frame_port (d : Core) (fuel : List Bool) (i : Fin 15) :
    (frame d fuel).stacks (ports i) = d.stacks i := by
  simp [frame,ports,i.isLt]

@[simp] theorem frame_fuel (d : Core) (fuel : List Bool) :
    (frame d fuel).stacks 15 = fuel := rfl

theorem frame_embed (d e : Core) (fuel : List Bool) :
    embedState id ports (frame d fuel) e = frame e fuel := by
  apply embedState_eq_of_ports id ports (frame d fuel) (frame e fuel) e
    Function.injective_id ports_injective
  · intro i; rfl
  · intro i hi; exact (hi ⟨i,rfl⟩).elim
  · intro i; exact frame_port e fuel i
  · intro i hi
    have h : ¬ i.val < 15 := by
      intro h
      exact hi ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    simp [frame,h]

def callStep : Code := .call (ProgramLinking.liftProgram stepProgram id ports)

theorem callStep_eval {t : Nat} {d e : Core} (h : Eval stepCommand t d e)
    (fuel : List Bool) :
    Eval callStep (t+1) (frame d fuel) (frame e fuel) := by
  have ht : Trace stepProgram (t+1) (d.withPC (some stepProgram.entry))
      (e.withPC none) := StructuredCalls.compiled_halt_trace h 1 2
  have he := eval_call_lifted stepProgram id ports (frame d fuel)
    Function.injective_id ports_injective (a := d) (b := e) ht
  rw [frame_embed,frame_embed] at he
  exact he

def ready (regs : Fin 8 → Bool) (c f a : List Bool) (y k : Nat) : Data :=
  frame (state (readRegs regs 6 7 (List.replicate k true).head?) c f a y [] [] [] [])
    (List.replicate k true)

def peekFuel : Code := .base (.atom (.peek 15 6 7))
def popFuel : Code := .base (.atom (.pop 15 6 7))

theorem peek_eval (regs : Fin 8 → Bool) (c f a : List Bool) (y k : Nat) :
    Eval peekFuel 1
      (frame (state regs c f a y [] [] [] []) (List.replicate k true))
      (ready regs c f a y k) := by
  exact .base (.atom _ _)

theorem ready_flag (regs : Fin 8 → Bool) (c f a : List Bool) (y k : Nat) :
    (ready regs c f a y k).regs 7 = decide (0 < k) := by
  cases k <;> rfl

theorem pop_eval (regs : Fin 8 → Bool) (c f a : List Bool) (y k : Nat) :
    Eval popFuel 1 (ready regs c f a y (k+1))
      (frame (state (readRegs (readRegs regs 6 7 (some true)) 6 7 (some true))
        c f a y [] [] [] []) (List.replicate k true)) := by
  have he : (StructuredProgram.Atom.pop (15 : Fin 16) (6 : Fin 8) 7).eval
      (ready regs c f a y (k+1)) =
      frame (state (readRegs (readRegs regs 6 7 (some true)) 6 7 (some true))
        c f a y [] [] [] []) (List.replicate k true) := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  rw [← he]
  exact .base (.atom _ _)

def body : Code := .seq popFuel (.seq callStep peekFuel)
def loop : Code := .while 7 body
def command : Code := .seq peekFuel loop

def iterationCost (n : Nat) : Nat := stepCost n+4
def timeBound (n d : Nat) : Nat := d*iterationCost n+3

theorem body_eval (regs : Fin 8 → Bool) (n j k : Nat) (c f a : List Bool)
    (hj : j < n) (hc : BinomialWord.valid n j ⟨c,a⟩)
    (hf : toNat f = n-j) (hfw : f.length ≤ n+1) :
    ∃ t rf c' f' a', t ≤ stepCost n+3 ∧
      Eval body t (ready regs c f a (j+1) (k+1))
        (ready rf c' f' a' (j+2) k) ∧
      BinomialWord.valid n (j+1) ⟨c',a'⟩ ∧
      toNat f' = n-(j+1) ∧ f'.length ≤ n+1 := by
  let r := readRegs (readRegs regs 6 7 (some true)) 6 7 (some true)
  obtain ⟨t,rf,c',f',a',ht,he,hv,hf',hw⟩ := step_eval r n j c f a hj hc hf hfw
  have hp := pop_eval regs c f a (j+1) k
  have hcall := callStep_eval he (List.replicate k true)
  have hpeek := peek_eval rf c' f' a' (j+2) k
  exact ⟨1+(t+1+1),rf,c',f',a',by omega,.seq hp (.seq hcall hpeek),hv,hf',hw⟩

/-- The loop consumes exactly k tokens, advancing the mathematical index
by k; its syntax and port assignments do not depend on n or k. -/
theorem loop_eval (regs : Fin 8 → Bool) (n j k : Nat) (c f a : List Bool)
    (hj : j+k ≤ n) (hc : BinomialWord.valid n j ⟨c,a⟩)
    (hf : toNat f = n-j) (hfw : f.length ≤ n+1) :
    ∃ t rf c' f' a', t ≤ k*iterationCost n+1 ∧
      Eval loop t (ready regs c f a (j+1) k)
        (ready rf c' f' a' (j+k+1) 0) ∧
      BinomialWord.valid n (j+k) ⟨c',a'⟩ ∧
      toNat f' = n-(j+k) ∧ f'.length ≤ n+1 := by
  induction k generalizing regs j c f a with
  | zero =>
    exact ⟨1,regs,c,f,a,by simp,.while_false (by rw [ready_flag]; rfl),hc,hf,hfw⟩
  | succ k ih =>
    obtain ⟨t,rs,c',f',a',ht,he,hv,hf',hw⟩ :=
      body_eval regs n j k c f a (by omega) hc hf hfw
    obtain ⟨u,rf,c'',f'',a'',hu,hl,hv',hf'',hw'⟩ :=
      ih rs (j+1) c' f' a' (by omega) hv hf' hw
    have he' : Eval loop (t+u+1) (ready regs c f a (j+1) (k+1))
        (ready rf c'' f'' a'' ((j+1)+k+1) 0) :=
      .while_true (by rw [ready_flag]; simp) he hl
    have hjk : j+1+k = j+(k+1) := by omega
    rw [hjk] at he' hv' hf''
    refine ⟨t+u+1,rf,c'',f'',a'',?_,he',hv',hf'',hw'⟩
    rw [Nat.succ_mul]
    unfold iterationCost at *
    omega

def program := StructuredCalls.compiled command 1 2

/-- The complete preloaded binomial loop, with real halted instruction
trace and both exact output words. Loading the factor and fuel is not
charged in this configuration-to-configuration theorem. -/
theorem program_eval (regs : Fin 8 → Bool) (n d : Nat) (f : List Bool)
    (hd : d ≤ n) (hf : toNat f = n) (hw : f.length ≤ n+1) :
    ∃ (t : Nat) (out : Data), t ≤ timeBound n d ∧
      Trace program t ((frame (state regs [true] f [true] 1 [] [] [] [])
        (List.replicate d true)).withPC (some program.entry)) (out.withPC none) ∧
      toNat (out.stacks 0) = (statsRun n d).1 ∧
      toNat (out.stacks 2) = (statsRun n d).2 ∧ out.stacks 15 = [] := by
  have hi : BinomialWord.valid n 0 ⟨[true],[true]⟩ := by
    refine ⟨rfl,rfl,?_,?_⟩ <;> change 1 ≤ n+1 <;> omega
  obtain ⟨t,rf,c',f',a',ht,he,hv,_,_⟩ :=
    loop_eval regs n 0 d [true] f [true] (by omega) hi (by simpa using hf) hw
  have hp := peek_eval regs [true] f [true] 1 d
  have h := StructuredCalls.compiled_halt_trace (Eval.seq hp he) 1 2
  refine ⟨1+t+1,_,?_,h,?_,?_,rfl⟩
  · unfold timeBound; omega
  · change toNat c' = (statsRun n d).1
    simpa only [Nat.zero_add] using hv.1
  · change toNat a' = (statsRun n d).2
    simpa only [Nat.zero_add] using hv.2.1

#print axioms step_eval
#print axioms callStep_eval
#print axioms pop_eval
#print axioms loop_eval
#print axioms program_eval
end GIR.Complexity.BinomialCountedLoop
