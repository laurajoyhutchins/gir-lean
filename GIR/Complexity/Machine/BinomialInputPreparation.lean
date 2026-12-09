import GIR.Complexity.Machine.BinomialCountedLoop
import OAI.Algorithms.SubexponentialSAT.CounterForPrograms

/-! Load the binomial machine from unary parameter data, using a fixed
carry program to convert n to binary. The incoming d tokens are already
the loop's fuel representation. No binary word or initial arithmetic
state is supplied by a host computation. -/
namespace GIR.Complexity.BinomialInputPreparation
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls BinaryArithmetic GIR.RobustRetrieval
open BinomialCountedLoop (Data Code frame)
open BinomialMachineStep (state)
set_option maxHeartbeats 400000

def loadState (regs : Fin 8 → Bool) (f : List Bool) (remaining d : Nat) : Data :=
  frame (state regs [] f [] 0 (List.replicate remaining true) [] [] [])
    (List.replicate d true)

def rawState (regs : Fin 8 → Bool) (n d : Nat) : Data :=
  loadState regs [] n d

def loadReady (regs : Fin 8 → Bool) (f : List Bool) (remaining d : Nat) : Data :=
  loadState (readRegs regs 6 7 (List.replicate remaining true).head?) f remaining d

def factorPorts : CounterForPrograms.Ports 8 16 where
  register := ⟨![0,1,2],by decide⟩
  counter := 1
  scratch := 10
  counter_ne_scratch := by decide

def increment : Code :=
  .call (ProgramLinking.liftProgram (CounterPrograms.rippleProgram true)
    factorPorts.register (CounterForPrograms.stackPorts factorPorts))

/-- A source-preserving increment of the binary factor. The unary input
cursor and unary fuel are not modified by the arithmetic subroutine. -/
theorem increment_eval (regs : Fin 8 → Bool) (f : List Bool) (k d : Nat) :
    ∃ t rf, t ≤ 8*f.length+8 ∧
      Eval increment t (loadState regs f k d)
        (loadState rf (CounterPrograms.ripple true f) k d) := by
  let x := loadState regs f k d
  let y := CounterForPrograms.install factorPorts x false false (regs 2)
    (CounterPrograms.ripple true f) []
  have h := eval_call_lifted (CounterPrograms.rippleProgram true)
    factorPorts.register (CounterForPrograms.stackPorts factorPorts) x
    factorPorts.register.injective (CounterForPrograms.stackPorts factorPorts).injective
    (CounterForPrograms.ripple_local_trace true (regs 0) (regs 1) (regs 2) f)
  change Eval increment (CounterPrograms.rippleCost true f+1)
    (CounterForPrograms.install factorPorts x (regs 0) (regs 1) (regs 2) f []) y at h
  have hx : CounterForPrograms.install factorPorts x (regs 0) (regs 1) (regs 2) f [] = x :=
    CounterForPrograms.install_self factorPorts x
  have hy : y = loadState y.regs (CounterPrograms.ripple true f) k d := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext i
      fin_cases i <;> first
        | exact CounterForPrograms.install_counter factorPorts x _ _ _ _ _
        | exact CounterForPrograms.install_scratch factorPorts x _ _ _ _ _
        | exact CounterForPrograms.install_other_stack factorPorts x _ _ _ _ _ _
            (by decide) (by decide)
  rw [hx,hy] at h
  exact ⟨_,y.regs,by have := CounterPrograms.rippleCost_le true f; omega,h⟩

def peekInput : Code := .base (.atom (.peek 4 6 7))
def popInput : Code := .base (.atom (.pop 4 6 7))

theorem peek_eval (regs : Fin 8 → Bool) (f : List Bool) (k d : Nat) :
    Eval peekInput 1 (loadState regs f k d) (loadReady regs f k d) :=
  .base (.atom _ _)

theorem ready_flag (regs : Fin 8 → Bool) (f : List Bool) (k d : Nat) :
    (loadReady regs f k d).regs 7 = decide (0 < k) := by
  cases k <;> rfl

theorem pop_eval (regs : Fin 8 → Bool) (f : List Bool) (k d : Nat) :
    Eval popInput 1 (loadReady regs f (k+1) d)
      (loadState (readRegs (readRegs regs 6 7 (some true)) 6 7 (some true)) f k d) := by
  have he : (StructuredProgram.Atom.pop (4 : Fin 16) (6 : Fin 8) 7).eval
      (loadReady regs f (k+1) d) =
      loadState (readRegs (readRegs regs 6 7 (some true)) 6 7 (some true)) f k d := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  rw [← he]
  exact .base (.atom _ _)

def loadBody : Code := .seq popInput (.seq increment peekInput)
def loadLoop : Code := .while 7 loadBody

/-- Each unary token contributes exactly one to the binary factor.
The conservative width envelope W bounds all intermediate factor words. -/
theorem loadLoop_eval (regs : Fin 8 → Bool) (f : List Bool) (k d W : Nat)
    (hw : f.length+k ≤ W) :
    ∃ t rf g, t ≤ k*(8*W+11)+1 ∧
      Eval loadLoop t (loadReady regs f k d) (loadReady rf g 0 d) ∧
      toNat g = toNat f+k ∧ g.length ≤ f.length+k := by
  induction k generalizing regs f with
  | zero =>
    exact ⟨1,regs,f,by simp,.while_false (by rw [ready_flag]; rfl),by simp,by simp⟩
  | succ k ih =>
    let r := readRegs (readRegs regs 6 7 (some true)) 6 7 (some true)
    let f' := CounterPrograms.ripple true f
    obtain ⟨t,rs,ht,he⟩ := increment_eval r f k d
    have hlen : f'.length ≤ f.length+1 := CounterPrograms.ripple_length_le true f
    have hval : toNat f' = toNat f+1 := by
      simpa only [f',CounterPrograms.value_eq_toNat] using CounterPrograms.value_increment f
    obtain ⟨u,rf,g,hu,hl,hg,hgw⟩ := ih rs f' (by omega)
    have hb : Eval loadBody (1+(t+1)) (loadReady regs f (k+1) d)
        (loadReady rs f' k d) :=
      .seq (pop_eval regs f k d) (.seq he (peek_eval rs f' k d))
    have hloop := Eval.while_true (by rw [ready_flag]; simp) hb hl
    refine ⟨1+(t+1)+u+1,rf,g,?_,hloop,?_,by omega⟩
    · rw [Nat.succ_mul]
      omega
    · omega

/-- The coefficient, inclusive sum, and divisor each start at one.
All three writes are performed by the fixed machine, not preloaded. -/
def seedBase : StructuredProgram.Cmd 8 16 :=
  .seq (.atom (.set 0 true))
    (.seq (.atom (.push 0 0)) (.seq (.atom (.push 2 0)) (.atom (.push 3 0))))

def seed : Code := .base seedBase

theorem seed_eval (regs : Fin 8 → Bool) (f : List Bool) (d : Nat) :
    Eval seed 4 (loadState regs f 0 d)
      (frame (state (Function.update regs 0 true) [true] f [true] 1 [] [] [] [])
        (List.replicate d true)) := by
  let x := loadState regs f 0 d
  let a := (StructuredProgram.Atom.set (0 : Fin 8) true).eval x
  let b := (StructuredProgram.Atom.push (0 : Fin 16) (0 : Fin 8)).eval a
  let c := (StructuredProgram.Atom.push (2 : Fin 16) (0 : Fin 8)).eval b
  let e := (StructuredProgram.Atom.push (3 : Fin 16) (0 : Fin 8)).eval c
  have h : StructuredProgram.Eval seedBase 4 x e :=
    .seq (.atom _ _) (.seq (.atom _ _) (.seq (.atom _ _) (.atom _ _)))
  have he : e = frame (state (Function.update regs 0 true) [true] f [true] 1 [] [] [] [])
      (List.replicate d true) := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  rw [he] at h
  exact .base h

def prepare : Code := .seq peekInput (.seq loadLoop seed)
def prepareBound (n : Nat) : Nat := n*(8*n+11)+6

/-- The input is just the two unary parameter words. The output is the
full arithmetic entry state including the binary factor and three seeds. -/
theorem prepare_eval (regs : Fin 8 → Bool) (n d : Nat) :
    ∃ t rf f, t ≤ prepareBound n ∧
      Eval prepare t (rawState regs n d)
        (frame (state rf [true] f [true] 1 [] [] [] []) (List.replicate d true)) ∧
      toNat f = n ∧ f.length ≤ n := by
  obtain ⟨t,rs,f,ht,he,hv,hw⟩ := loadLoop_eval regs [] n d n (by simp)
  let r := readRegs rs 6 7 none
  have hp := peek_eval regs [] n d
  have hs := seed_eval r f d
  refine ⟨1+(t+4),Function.update r 0 true,f,?_,.seq hp (.seq he hs),?_,?_⟩
  · unfold prepareBound; omega
  · simpa [BinaryArithmetic.toNat] using hv
  · simpa using hw

def command : Code := .seq prepare BinomialCountedLoop.command
def program := StructuredCalls.compiled command 4 2

def totalBound (n d : Nat) : Nat :=
  prepareBound n + BinomialCountedLoop.timeBound n d

/-- The actual halted trace includes every preparation instruction.
No factor encoding or arithmetic seed is assumed in the starting state.
The two unary parameter words are the input boundary. -/
theorem program_eval_width (regs : Fin 8 → Bool) (n d : Nat) (hd : d ≤ n) :
    ∃ (t : Nat) (out : Data), t ≤ totalBound n d ∧
      Trace program t ((rawState regs n d).withPC (some program.entry)) (out.withPC none) ∧
      toNat (out.stacks 0) = (statsRun n d).1 ∧
      toNat (out.stacks 2) = (statsRun n d).2 ∧ out.stacks 15 = [] ∧
      (out.stacks 0).length ≤ n+1 := by
  obtain ⟨t,rs,f,ht,hp,hf,hw⟩ := prepare_eval regs n d
  have hi : BinomialWord.valid n 0 ⟨[true],[true]⟩ := by
    refine ⟨rfl,rfl,?_,?_⟩ <;> change 1 ≤ n+1 <;> omega
  obtain ⟨u,rf,c',f',a',hu,hl,hv,_,_⟩ :=
    BinomialCountedLoop.loop_eval rs n 0 d [true] f [true] (by omega) hi
      (by simpa using hf) (by omega)
  have hpeek := BinomialCountedLoop.peek_eval rs [true] f [true] 1 d
  have he := Eval.seq hp (Eval.seq hpeek hl)
  have htrace := StructuredCalls.compiled_halt_trace he 4 2
  refine ⟨t+(1+u)+1,_,?_,htrace,?_,?_,rfl,?_⟩
  · unfold totalBound BinomialCountedLoop.timeBound; omega
  · change toNat c' = (statsRun n d).1
    simpa only [Nat.zero_add] using hv.1
  · change toNat a' = (statsRun n d).2
    simpa only [Nat.zero_add] using hv.2.1
  · exact hv.2.2.1

theorem program_eval (regs : Fin 8 → Bool) (n d : Nat) (hd : d ≤ n) :
    ∃ (t : Nat) (out : Data), t ≤ totalBound n d ∧
      Trace program t ((rawState regs n d).withPC (some program.entry)) (out.withPC none) ∧
      toNat (out.stacks 0) = (statsRun n d).1 ∧
      toNat (out.stacks 2) = (statsRun n d).2 ∧ out.stacks 15 = [] := by
  obtain ⟨t,out,ht,he,hc,ha,hclear,_⟩ := program_eval_width regs n d hd
  exact ⟨t,out,ht,he,hc,ha,hclear⟩

/-- A generous uniform cubic bound, including parameter conversion,
initialization, loop control and final halt. -/
theorem totalBound_cubic (n d : Nat) (hd : d ≤ n) :
    totalBound n d ≤ 2400*(n+2)^3 := by
  have hm : d*BinomialCountedLoop.iterationCost n ≤ n*BinomialCountedLoop.iterationCost n :=
    Nat.mul_le_mul_right _ hd
  unfold BinomialCountedLoop.iterationCost BinomialCountedLoop.stepCost at hm
  unfold totalBound prepareBound BinomialCountedLoop.timeBound
    BinomialCountedLoop.iterationCost BinomialCountedLoop.stepCost
  nlinarith [Nat.zero_le n, Nat.zero_le (n*n), Nat.zero_le (n*n*n)]

#print axioms increment_eval
#print axioms loadLoop_eval
#print axioms seed_eval
#print axioms prepare_eval
#print axioms program_eval_width
#print axioms program_eval
#print axioms totalBound_cubic
end GIR.Complexity.BinomialInputPreparation
