import OAI.Algorithms.SubexponentialSAT.CounterForPrograms
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram
import GIR.RobustRetrieval.Coefficient

/-! Source-preserving unary parity subroutine. On the nonzero retrieval
branch d < miss, the cutoff is bounded by mask width. Traverse the
cutoff once, toggle a bit per token, restore the original word, then
emit one negative-sign bit to a separate stack. No host modulo
operation is executed. -/
namespace GIR.Complexity.RetrievalCutoffParity
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
set_option maxHeartbeats 400000

abbrev Data := StructuredProgram.State 4 3
abbrev Code := Cmd 4 3

def data (rs : Fin 4 → Bool) (x y : Nat) : Data :=
  ⟨rs,fun i => match i.val with
    | 0 => List.replicate x true
    | 1 => List.replicate y true
    | _ => []⟩

def ready (rs : Fin 4 → Bool) (x y : Nat) : Data :=
  data (readRegs rs 0 1 (List.replicate x true).head?) x y

def body : StructuredProgram.Cmd 4 3 :=
  .seq (.atom (.pop 0 0 1))
    (.seq (.atom (.push 1 0))
      (.seq (.atom (.bnot 3 3)) (.atom (.peek 0 0 1))))

def loop : StructuredProgram.Cmd 4 3 := .while 1 body

theorem ready_flag (rs : Fin 4 → Bool) (x y : Nat) :
    (ready rs x y).regs 1 = decide (0 < x) := by
  cases x <;> rfl

theorem body_eval (rs : Fin 4 → Bool) (x y : Nat) :
    ∃ rf, StructuredProgram.Eval body 4 (ready rs (x+1) y) (ready rf x (y+1)) ∧
      rf 3 = !rs 3 := by
  let a := (StructuredProgram.Atom.pop (0 : Fin 3) (0 : Fin 4) 1).eval
    (ready rs (x+1) y)
  let b := (StructuredProgram.Atom.push (1 : Fin 3) (0 : Fin 4)).eval a
  let c := (StructuredProgram.Atom.bnot (3 : Fin 4) 3 : StructuredProgram.Atom 4 3).eval b
  let e := (StructuredProgram.Atom.peek (0 : Fin 3) (0 : Fin 4) 1).eval c
  have he : StructuredProgram.Eval body 4 (ready rs (x+1) y) e :=
    .seq (.atom _ _) (.seq (.atom _ _) (.seq (.atom _ _) (.atom _ _)))
  have hend : e = ready c.regs x (y+1) := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  rw [hend] at he
  exact ⟨c.regs,he,rfl⟩

/-- The parity accumulator is complemented exactly once per input token.
All visited tokens reside on the temporary stack at the loop exit. -/
theorem loop_eval (rs : Fin 4 → Bool) (x y : Nat) :
    ∃ rf, StructuredProgram.Eval loop (5*x+1) (ready rs x y) (ready rf 0 (y+x)) ∧
      rf 3 = if x % 2 = 0 then rs 3 else !rs 3 := by
  induction x generalizing rs y with
  | zero =>
    exact ⟨rs,.while_false (by rw [ready_flag]; rfl),rfl⟩
  | succ x ih =>
    obtain ⟨rt,he,hflip⟩ := body_eval rs x y
    obtain ⟨rf,hl,hpar⟩ := ih rt (y+1)
    have h := StructuredProgram.Eval.while_true
      (show (ready rs (x+1) y).regs 1 = true by rw [ready_flag]; simp) he hl
    rw [show y+1+x = y+(x+1) by omega] at h
    refine ⟨rf,?_,?_⟩
    · have ht : 4 + (5*x+1) + 1 = 5*(x+1)+1 := by omega
      rw [← ht]
      exact h
    · rw [hpar,hflip]
      by_cases hx : x % 2 = 0
      · have hs : (x+1)%2 ≠ 0 := by omega
        simp [hx,hs]
      · have hs : (x+1)%2 = 0 := by omega
        simp [hx,hs]

def start : Code := .base (.seq (.atom (.set 3 true)) (.atom (.peek 0 0 1)))
def restore : Code := .call (StackRoutines.transferProgram 1 0 0 1)
def emit : Code := .base (.atom (.push 2 3))
def command : Code := .seq start (.seq (.base loop) (.seq restore emit))

def result (rs : Fin 4 → Bool) (d : Nat) (negative : Bool) : Data :=
  ⟨rs,fun i => match i.val with
    | 0 => List.replicate d true
    | 2 => [negative]
    | _ => []⟩

theorem command_eval (rs : Fin 4 → Bool) (d : Nat) :
    ∃ rf, Eval command (8*d+7) (data rs d 0)
      (result rf d (decide (d%2=0))) := by
  let r := Function.update rs 3 true
  have hstart : Eval start 2 (data rs d 0) (ready r d 0) :=
    .base (.seq (.atom _ _) (.atom _ _))
  obtain ⟨rf,hl,hpar⟩ := loop_eval r d 0
  rw [Nat.zero_add] at hl
  let a := ready rf 0 d
  have hrestore := ListRegisterProgram.transfer_run (1 : Fin 3) 0 (0 : Fin 4) 1
    (by decide) (by decide) a.regs a.stacks
  let rr := readRegs a.regs 0 1 none
  have hs : StackRoutines.transferStacks 1 0 a.stacks = (data rr d 0).stacks := by
    funext i
    fin_cases i <;> simp [a,ready,data,StackRoutines.transferStacks,Function.update]
  have hlen : (a.stacks 1).length = d := by simp [a, ready, data]
  rw [hs, hlen] at hrestore
  change Trace (StackRoutines.transferProgram (1 : Fin 3) 0 (0 : Fin 4) 1)
    (3*d+3) (a.withPC (some (StackRoutines.transferProgram (1 : Fin 3) 0 (0 : Fin 4) 1).entry))
    ((data rr d 0).withPC none) at hrestore
  have hr : Eval restore (3*d+3) a (data rr d 0) := .call _ hrestore
  have hsign : rr 3 = decide (d%2=0) := by
    change rf 3 = decide (d%2=0)
    rw [hpar]
    by_cases h : d%2=0 <;> simp [h,r]
  have hout : (StructuredProgram.Atom.push (2 : Fin 3) (3 : Fin 4)).eval (data rr d 0) =
      result rr d (decide (d%2=0)) := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext i
      fin_cases i <;> simp [data,result,StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,hsign]
  have hem : Eval emit 1 (data rr d 0) (result rr d (decide (d%2=0))) := by
    rw [← hout]
    exact .base (.atom _ _)
  have h : Eval command (2+((5*d+1)+((3*d+3)+1))) (data rs d 0)
      (result rr d (decide (d%2=0))) :=
    Eval.seq hstart (Eval.seq (.base hl) (Eval.seq hr hem))
  have ht : 2+((5*d+1)+((3*d+3)+1)) = 8*d+7 := by omega
  rw [ht] at h
  exact ⟨rr,h⟩

def program := StructuredCalls.compiled command 0 2

theorem program_eval (rs : Fin 4 → Bool) (d : Nat) :
    ∃ rf, Trace program (8*d+8)
      ((data rs d 0).withPC (some program.entry))
      ((result rf d (decide (d%2=0))).withPC none) := by
  obtain ⟨rf,h⟩ := command_eval rs d
  exact ⟨rf,by simpa only [program] using StructuredCalls.compiled_halt_trace h 0 2⟩

theorem sign_decode (d z : Nat) :
    (if decide (d%2=0) then -(z : Int) else (z : Int)) = GIR.Linear.tailSign d z := by
  by_cases h : d%2=0 <;> simp [GIR.Linear.tailSign,h]

#print axioms body_eval
#print axioms loop_eval
#print axioms command_eval
#print axioms program_eval
#print axioms sign_decode
end GIR.Complexity.RetrievalCutoffParity
