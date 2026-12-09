import GIR.Complexity.Machine.BinomialStepBoundary
import GIR.Complexity.Machine.DivisionTrace
import OAI.Algorithms.SubexponentialSAT.ArithmeticCalls
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases

/-! Fixed-port composition for a single preloaded consecutive binomial
update. The vendor multiplier/adder preserve their sources. A measured
transfer reverses the product into the division cursor; division consumes
that cursor. Output words are not normalized by this command. -/
namespace GIR.Complexity.BinomialMachineStep
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls BinaryArithmetic GIR.RobustRetrieval
open GIR.Complexity.BinomialStepBoundary

set_option maxHeartbeats 400000

abbrev Data := StructuredProgram.State 8 15
abbrev Code := Cmd 8 15

/-- Persistent inputs: coefficient, factor, inclusive sum, unary divisor.
Ports 4--9 are stage outputs and division work, ports 10--14 arithmetic
scratch. The logical layout does not depend on any numerical parameter. -/
def state (regs : Fin 8 → Bool) (c f a : List Bool) (y : Nat)
    (product input quotient total : List Bool) : Data :=
  ⟨regs, fun i => match i.val with
    | 0 => c
    | 1 => f
    | 2 => a
    | 3 => List.replicate y true
    | 4 => product
    | 7 => input
    | 8 => quotient
    | 9 => total
    | _ => []⟩

def work : Fin 5 ↪ Fin 15 where
  toFun := ![10,11,12,13,14]
  inj' := by decide

def mulPorts : ArithmeticCalls.Ports 15 where
  left := 0
  right := 1
  out := 4
  work := work
  out_ne_left := by decide
  out_ne_right := by decide
  work_ne_left := by decide
  work_ne_right := by decide
  work_ne_out := by decide

def addPorts : ArithmeticCalls.Ports 15 where
  left := 2
  right := 8
  out := 9
  work := work
  out_ne_left := by decide
  out_ne_right := by decide
  work_ne_left := by decide
  work_ne_right := by decide
  work_ne_out := by decide

def divRegs : Fin 4 → Fin 8 := ![0,1,2,3]
def divStacks : Fin 5 → Fin 15 := ![5,3,6,7,8]

theorem divRegs_injective : Function.Injective divRegs := by decide
theorem divStacks_injective : Function.Injective divStacks := by decide

def multiply : Code := ArithmeticCalls.multiplyAt mulPorts
def reverseProduct : Code := .call (StackRoutines.transferProgram 4 7 0 1)
def divide : Code := .call (ProgramLinking.liftProgram DivisionMachine.program divRegs divStacks)
def addSum : Code := ArithmeticCalls.addAt addPorts
def command : Code := .seq multiply (.seq reverseProduct (.seq divide addSum))

theorem multiply_eval (regs : Fin 8 → Bool) (c f a : List Bool) (y : Nat) :
    ∃ t rf w, Eval multiply t (state regs c f a y [] [] [] [])
        (state rf c f a y w [] [] []) ∧
      toNat w = toNat c * toNat f ∧ w.length ≤ c.length+f.length+1 ∧
      t ≤ 100*(c.length+f.length+1)^2 := by
  let d := state regs c f a y [] [] [] []
  have hv : ArithmeticCalls.Valid mulPorts d := by
    constructor
    · rfl
    · intro i; fin_cases i <;> rfl
  obtain ⟨t,rf,w,he,hv,hw,ht⟩ := ArithmeticCalls.multiplyAt_eval mulPorts d hv
  have hs : Function.update d.stacks mulPorts.out w =
      (state rf c f a y w [] [] []).stacks := by
    funext i
    fin_cases i <;> rfl
  rw [hs] at he
  exact ⟨t,rf,w,he,hv,hw,ht⟩

theorem reverse_eval (regs : Fin 8 → Bool) (c f a w : List Bool) (y : Nat) :
    Eval reverseProduct (3*w.length+3) (state regs c f a y w [] [] [])
      (state (readRegs regs 0 1 none) c f a y [] w.reverse [] []) := by
  let d := state regs c f a y w [] [] []
  have he := ListRegisterProgram.transfer_run (4 : Fin 15) 7 (0 : Fin 8) 1
    (by decide) (by decide) d.regs d.stacks
  have hs : StackRoutines.transferStacks 4 7 d.stacks =
      (state (readRegs regs 0 1 none) c f a y [] w.reverse [] []).stacks := by
    funext i
    fin_cases i <;> simp [d,state,StackRoutines.transferStacks,Function.update]
  rw [hs] at he
  exact .call _ he

/-- The divisor is unchanged, the product cursor is emptied, and exact
binomial division leaves no live remainder or scratch tokens. -/
theorem divide_eval (regs : Fin 8 → Bool) (c f a w : List Bool) (n j : Nat)
    (hw : toNat w = (statsRun n j).1*(n-j)) :
    ∃ t rf q, Eval divide t (state regs c f a (j+1) [] w.reverse [] [])
        (state rf c f a (j+1) [] [] q []) ∧
      toNat q = (statsRun n (j+1)).1 ∧ q.length = w.length ∧
      t ≤ w.length*(19*(j+1)+17)+3 := by
  let den := List.replicate (j+1) ()
  let d := state regs c f a (j+1) [] w.reverse [] []
  have hd : 0 < den.length := by simp [den]
  obtain ⟨t,rs,ht,he⟩ := DivisionMachine.command_eval (regs ∘ divRegs) den w hd
  have hb := product_division n j w hw
  dsimp only at hb
  let q := (SmallDivisor.divideWord den w).1
  have hrem : (SmallDivisor.divideWord den w).2 = [] := hb.2.1
  rw [hrem] at he
  simp only [List.length_nil] at he
  have hlen : den.length = j+1 := by simp [den]
  rw [hlen] at he ht
  let x := DivisionMachine.frame (UnaryCancelMachine.data (regs ∘ divRegs) 0 (j+1) 0) w.reverse []
  let z := DivisionMachine.ready rs 0 (j+1) [] q
  change StructuredProgram.Eval DivisionMachine.command t x z at he
  have htrace : Trace DivisionMachine.program (t+1)
      (x.withPC (some DivisionMachine.program.entry)) (z.withPC none) :=
    StructuredProgram.compiled_halt_trace he 3 4
  have hcall := eval_call_lifted DivisionMachine.program divRegs divStacks d
    divRegs_injective divStacks_injective (a := x) (b := z) htrace
  have hstart : embedState divRegs divStacks d x = d := by
    apply embedState_eq_of_ports divRegs divStacks d d x divRegs_injective divStacks_injective
    · intro i; rfl
    · intro i hi; rfl
    · intro i; fin_cases i <;> rfl
    · intro i hi; rfl
  let rf := (embedState divRegs divStacks d z).regs
  have hend : embedState divRegs divStacks d z =
      state rf c f a (j+1) [] [] q [] := by
    apply embedState_eq_of_ports divRegs divStacks d _ z divRegs_injective divStacks_injective
    · intro i; exact embedState_register divRegs divStacks d z divRegs_injective i
    · intro i hi; exact embedState_register_frame divRegs divStacks d z i hi
    · intro i; fin_cases i <;> rfl
    · intro i hi
      fin_cases i <;> first | rfl | exact (hi ⟨3,rfl⟩).elim | exact (hi ⟨4,rfl⟩).elim
  rw [hstart,hend] at hcall
  exact ⟨t+1,rf,q,hcall,hb.1,hb.2.2,by omega⟩

theorem add_eval (regs : Fin 8 → Bool) (c f a q : List Bool) (y : Nat) :
    ∃ t rf s, Eval addSum t (state regs c f a y [] [] q [])
        (state rf c f a y [] [] q s) ∧
      toNat s = toNat a+toNat q ∧ s.length ≤ a.length+q.length+1 ∧
      t ≤ 100*(a.length+q.length+1)^2 := by
  let d := state regs c f a y [] [] q []
  have hv : ArithmeticCalls.Valid addPorts d := by
    constructor
    · rfl
    · intro i; fin_cases i <;> rfl
  obtain ⟨t,rf,s,he,hv,hw,ht⟩ := ArithmeticCalls.addAt_eval addPorts d hv
  have hs : Function.update d.stacks addPorts.out s =
      (state rf c f a y [] [] q s).stacks := by
    funext i
    fin_cases i <;> rfl
  rw [hs] at he
  exact ⟨t,rf,s,he,hv,hw,ht⟩

/-- One actual linked update on preloaded bounded words. Normalization
of returned words is a separately qualified arithmetic boundary, not
an operation silently charged to this command. -/
theorem command_eval (regs : Fin 8 → Bool) (n j : Nat) (c f a : List Bool)
    (hj : j < n) (hc : BinomialWord.valid n j ⟨c,a⟩)
    (hf : toNat f = n-j) (hfw : f.length ≤ n+1) :
    ∃ t rf q s, Eval command t (state regs c f a (j+1) [] [] [] [])
        (state rf c f a (j+1) [] [] q s) ∧
      toNat q = (statsRun n (j+1)).1 ∧ toNat s = (statsRun n (j+1)).2 ∧
      BinomialWord.valid n (j+1) ⟨trimBits q,trimBits s⟩ ∧
      q.length ≤ 2*(n+1)+1 ∧ s.length ≤ 3*(n+1)+2 ∧
      t ≤ stepBound (n+1) := by
  obtain ⟨hcv,hav,hcw,haw⟩ := hc
  change toNat c = (statsRun n j).1 at hcv
  change toNat a = (statsRun n j).2 at hav
  change c.length ≤ n+1 at hcw
  change a.length ≤ n+1 at haw
  obtain ⟨tm,rm,w,hm,hmv,hmw,hmt⟩ := multiply_eval regs c f a (j+1)
  rw [hcv,hf] at hmv
  have hr := reverse_eval rm c f a w (j+1)
  obtain ⟨td,rd,q,hd,hq,hqw,hdt⟩ := divide_eval (readRegs rm 0 1 none) c f a w n j hmv
  obtain ⟨ta,ra,s,ha,hsv,hsw,hat⟩ := add_eval rd c f a q (j+1)
  have hs : toNat s = (statsRun n j).2+toNat q := by rw [hsv,hav]
  have hnext := normalize_step n j q s hq hs
  have hsum : toNat s = (statsRun n (j+1)).2 := by rw [hs,hq,sum_next]
  have hw : w.length ≤ 2*(n+1)+1 := by omega
  have hqwidth : q.length ≤ 2*(n+1)+1 := by omega
  have hswidth : s.length ≤ 3*(n+1)+2 := by omega
  have hmul : tm ≤ 100*(2*(n+1)+1)^2 :=
    hmt.trans (Nat.mul_le_mul_left 100
      (Nat.pow_le_pow_left (show c.length+f.length+1 ≤ 2*(n+1)+1 by omega) 2))
  have hdiv : td ≤ (2*(n+1)+1)*(19*(n+1)+17)+3 :=
    hdt.trans (Nat.add_le_add_right
      (Nat.mul_le_mul hw (show 19*(j+1)+17 ≤ 19*(n+1)+17 by omega)) 3)
  have hadd : ta ≤ 100*(3*(n+1)+2)^2 :=
    hat.trans (Nat.mul_le_mul_left 100
      (Nat.pow_le_pow_left (show a.length+q.length+1 ≤ 3*(n+1)+2 by omega) 2))
  refine ⟨_,ra,q,s,.seq hm (.seq hr (.seq hd ha)),hq,hsum,hnext,hqwidth,hswidth,?_⟩
  change tm+(3*w.length+3+(td+ta)) ≤ stepBound (n+1)
  unfold stepBound
  omega

#print axioms divRegs_injective
#print axioms divStacks_injective
#print axioms multiply_eval
#print axioms reverse_eval
#print axioms divide_eval
#print axioms add_eval
#print axioms command_eval
end GIR.Complexity.BinomialMachineStep
