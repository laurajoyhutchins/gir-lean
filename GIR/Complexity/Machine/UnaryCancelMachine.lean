import OAI.Algorithms.SubexponentialSAT.StructuredProgram
import GIR.Complexity.Representation.SmallDivisor

/-! A destructive paired cancellation loop on actual finite Boolean stacks.
Matched unary cells are buffered, so a later wrapper can restore the divisor
and roll back a failed subtraction. This module meters the loop itself. -/
namespace GIR.Complexity.UnaryCancelMachine
open OAI.Algorithms.SubexponentialSAT.StructuredProgram
open OAI.Algorithms.SubexponentialSAT.BitProgram

abbrev Data := State 4 3
abbrev Code := Cmd 4 3

/-- Reg 0 is the most recently inspected bit, regs 1 and 2 are presence
flags, and reg 3 is the conjunction of the two flags. -/
def refresh : Code :=
  .seq (.atom (.peek 0 0 1))
    (.seq (.atom (.peek 1 0 2)) (.atom (.band 3 1 2)))

def body : Code :=
  .seq (.atom (.pop 0 0 1))
    (.seq (.atom (.pop 1 0 2))
      (.seq (.atom (.push 2 0)) refresh))

def pairCommand : Code := .seq refresh (.while 3 body)

/-- Unary stacks carry only true bits. The third stack records the number
of matched cells. -/
def data (regs : Fin 4 → Bool) (x y z : Nat) : Data :=
  ⟨regs, fun i => if i = 0 then List.replicate x true
    else if i = 1 then List.replicate y true else List.replicate z true⟩

def ready (x y z : Nat) : Data := data
  (fun i => if i = 1 then decide (0 < x)
    else if i = 3 then decide (0 < x ∧ 0 < y) else decide (0 < y)) x y z

private theorem regs_ext (f g : Fin 4 → Bool)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> assumption

private theorem stacks_ext (f g : Fin 3 → List Bool)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> assumption

private theorem state_eq (a b : Data) (hr : a.regs = b.regs) (hs : a.stacks = b.stacks) : a = b := by
  cases a; cases b; simp_all

private theorem refresh_eval (regs : Fin 4 → Bool) (x y z : Nat) :
    Eval refresh 3 (data regs x y z) (ready x y z) := by
  let a := (Atom.peek 0 0 1 : Atom 4 3).eval (data regs x y z)
  let b := (Atom.peek 1 0 2 : Atom 4 3).eval a
  let c := (Atom.band 3 1 2 : Atom 4 3).eval b
  have he : Eval refresh 3 (data regs x y z) c :=
    .seq (.atom _ _) (.seq (.atom _ _) (.atom _ _))
  have hc : c = ready x y z := by
    apply state_eq
    · apply regs_ext <;> cases x <;> cases y <;>
        simp [c,b,a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,data,ready,List.replicate_succ,Function.update]
    · apply stacks_ext <;> rfl
  rwa [hc] at he

private theorem body_eval (x y z : Nat) :
    Eval body 6 (ready (x+1) (y+1) z) (ready x y (z+1)) := by
  let a := (Atom.pop 0 0 1 : Atom 4 3).eval (ready (x+1) (y+1) z)
  let b := (Atom.pop 1 0 2 : Atom 4 3).eval a
  let c := (Atom.push 2 0 : Atom 4 3).eval b
  have hc : c = data c.regs x y (z+1) := by
    apply state_eq c (data c.regs x y (z+1)) rfl
    apply stacks_ext <;>
      simp [c,b,a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,data,ready,List.replicate_succ,Function.update]
  have hr := refresh_eval c.regs x y (z+1)
  rw [← hc] at hr
  exact .seq (.atom _ _) (.seq (.atom _ _) (.seq (.atom _ _) hr))

/-- Both operands are traversed together. The guard is tested once per
matched cell and once at exit; each body executes six stack/register atoms. -/
theorem loop_eval (x y z : Nat) :
    Eval (.while 3 body) (7*min x y+1) (ready x y z)
      (ready (x-y) (y-x) (z+min x y)) := by
  induction x generalizing y z with
  | zero =>
    simpa [ready] using (Eval.while_false (body:=body) (a:=ready 0 y z) (test:=3) (by simp [ready,data]))
  | succ x ih =>
    cases y with
    | zero =>
      simpa [ready] using (Eval.while_false (body:=body) (a:=ready (x+1) 0 z) (test:=3) (by simp [ready,data]))
    | succ y =>
      have ht : (ready (x+1) (y+1) z).regs 3 = true := by simp [ready,data]
      have h := Eval.while_true ht (body_eval x y z) (ih y (z+1))
      have hm : min (x+1) (y+1) = min x y+1 := by omega
      simp only [hm,Nat.mul_add,Nat.mul_one,Nat.succ_sub_succ_eq_sub] at ⊢
      rw [show z+(min x y+1) = z+1+min x y by omega,
        show 7*min x y+7+1 = 6+(7*min x y+1)+1 by omega]
      exact h

/-- Exact instruction count and endpoint of the structured command.
This is independent of any unbounded host integer operation. -/
theorem pairCommand_eval (regs : Fin 4 → Bool) (x y z : Nat) :
    Eval pairCommand (7*min x y+4) (data regs x y z)
      (ready (x-y) (y-x) (z+min x y)) := by
  have h := Eval.seq (refresh_eval regs x y z) (loop_eval x y z)
  rw [show 7*min x y+4 = 3+(7*min x y+1) by omega]
  exact h

/-- Preserve the success flag in register 3 while moving buffered cells
back to the divisor. On failure each cell also returns to the candidate. -/
def restoreInit : Code :=
  .seq (.atom (.bnot 3 2)) (.atom (.pop 2 0 1))

def restoreBody : Code :=
  .seq (.atom (.push 1 0))
    (.seq (.ite 3 .skip (.atom (.push 0 0))) (.atom (.pop 2 0 1)))

def restoreCommand : Code := .seq restoreInit (.while 1 restoreBody)

def restoreReady (failed : Bool) (x y z : Nat) : Data :=
  data (fun i => if i = 3 then !failed else if i = 2 then failed else decide (0 < z))
    x y (z-1)

private theorem restoreInit_eval (x y z : Nat) :
    Eval restoreInit 2 (ready x y z) (restoreReady (decide (0 < y)) x y z) := by
  let a := (Atom.bnot 3 2 : Atom 4 3).eval (ready x y z)
  let b := (Atom.pop 2 0 1 : Atom 4 3).eval a
  have he : Eval restoreInit 2 (ready x y z) b := .seq (.atom _ _) (.atom _ _)
  have hb : b = restoreReady (decide (0 < y)) x y z := by
    apply state_eq
    · apply regs_ext <;> cases z <;>
        simp [b,a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,data,ready,restoreReady,List.replicate_succ,Function.update]
    · apply stacks_ext <;> cases z <;>
        simp [b,a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,data,ready,restoreReady,List.replicate_succ,Function.update]
  rwa [hb] at he

private theorem restoreBody_eval (failed : Bool) (x y z : Nat) :
    Eval restoreBody (if failed then 4 else 3) (restoreReady failed x y (z+1))
      (restoreReady failed (x+(if failed then 1 else 0)) (y+1) z) := by
  let a := (Atom.push 1 0 : Atom 4 3).eval (restoreReady failed x y (z+1))
  cases failed with
  | false =>
    let b := (Atom.pop 2 0 1 : Atom 4 3).eval a
    have ha : a.regs 3 = true := by rfl
    have he : Eval restoreBody 3 (restoreReady false x y (z+1)) b :=
      .seq (.atom _ _) (.seq (.ite_true ha (.skip _)) (.atom _ _))
    have hb : b = restoreReady false (x+0) (y+1) z := by
      apply state_eq
      · apply regs_ext <;> cases z <;>
          simp [b,a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,data,restoreReady,List.replicate_succ,Function.update]
      · apply stacks_ext <;> cases z <;>
          simp [b,a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,data,restoreReady,List.replicate_succ,Function.update]
    rw [hb] at he
    exact he
  | true =>
    let b := (Atom.push 0 0 : Atom 4 3).eval a
    let c := (Atom.pop 2 0 1 : Atom 4 3).eval b
    have ha : a.regs 3 = false := by rfl
    have he : Eval restoreBody 4 (restoreReady true x y (z+1)) c :=
      .seq (.atom _ _) (.seq (.ite_false ha (.atom _ _)) (.atom _ _))
    have hc : c = restoreReady true (x+1) (y+1) z := by
      apply state_eq
      · apply regs_ext <;> cases z <;>
          simp [c,b,a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,data,restoreReady,List.replicate_succ,Function.update]
      · apply stacks_ext <;> cases z <;>
          simp [c,b,a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,data,restoreReady,List.replicate_succ,Function.update]
    rw [hc] at he
    exact he

/-- Restore every matched token. Failure rolls back the tentative subtraction. -/
theorem restoreLoop_eval (failed : Bool) (x y z : Nat) :
    Eval (.while 1 restoreBody) ((if failed then 5 else 4)*z+1)
      (restoreReady failed x y z)
      (restoreReady failed (x+(if failed then z else 0)) (y+z) 0) := by
  induction z generalizing x y with
  | zero =>
    have h := Eval.while_false (body:=restoreBody) (a:=restoreReady failed x y 0) (test:=1) (by simp [restoreReady,data])
    simpa using h
  | succ z ih =>
    have ht : (restoreReady failed x y (z+1)).regs 1 = true := by simp [restoreReady,data]
    have h := Eval.while_true ht (restoreBody_eval failed x y z) (ih (x+(if failed then 1 else 0)) (y+1))
    cases failed
    · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at h ⊢
      rw [show 4*(z+1)+1 = 3+(4*z+1)+1 by omega,show y+(z+1) = y+1+z by omega]
      exact h
    · simp only [ite_true] at h ⊢
      rw [show 5*(z+1)+1 = 4+(5*z+1)+1 by omega,show y+(z+1) = y+1+z by omega,show x+(z+1) = x+1+z by omega]
      exact h

def cancelCommand : Code := .seq pairCommand restoreCommand

/-- Fully restore the divisor, clear the scratch, and expose the success
flag. The candidate is reduced exactly when the divisor fits. -/
theorem cancelCommand_eval (regs : Fin 4 → Bool) (x y : Nat) :
    ∃ t, t ≤ 12*y+7 ∧
      Eval cancelCommand t (data regs x y 0)
        (restoreReady (decide (x < y)) (if x < y then x else x-y) y 0) := by
  have hpair := pairCommand_eval regs x y 0
  simp only [Nat.zero_add] at hpair
  have hr := restoreInit_eval (x-y) (y-x) (min x y)
  have hl := restoreLoop_eval (decide (0 < y-x)) (x-y) (y-x) (min x y)
  have he := Eval.seq hpair (Eval.seq hr hl)
  have hd : decide (0 < y-x) = decide (x < y) := by
    by_cases h : x < y
    · simp [h, show 0 < y-x by omega]
    · simp [h, show ¬ 0 < y-x by omega]
  rw [hd] at he
  by_cases h : x < y
  · simp only [h,decide_true,ite_true] at he ⊢
    have hm : min x y = x := Nat.min_eq_left (by omega)
    rw [hm] at he
    rw [show x-y+x = x by omega,show y-x+x = y by omega] at he
    exact ⟨_,by omega,he⟩
  · simp only [h,decide_false, Bool.false_eq_true,ite_false,Nat.add_zero] at he ⊢
    have hm : min x y = y := Nat.min_eq_right (by omega)
    rw [hm,show y-x+y = y by omega] at he
    exact ⟨_,by omega,he⟩

/-- Bind the finite-stack result to the already proved source cancellation.
No host integer comparison is an instruction of the command. -/
theorem cancelCommand_refines (regs : Fin 4 → Bool) (xs ys : List Unit) :
    ∃ t out, t ≤ 12*ys.length+7 ∧
      Eval cancelCommand t (data regs xs.length ys.length 0) out ∧
      out.stacks 1 = List.replicate ys.length true ∧ out.stacks 2 = [] ∧
      (match SmallDivisor.cancel xs ys with
      | none => out.regs 3 = false ∧ out.stacks 0 = List.replicate xs.length true
      | some zs => out.regs 3 = true ∧ out.stacks 0 = List.replicate zs.length true) := by
  obtain ⟨t,ht,he⟩ := cancelCommand_eval regs xs.length ys.length
  refine ⟨t,_,ht,he,by simp [restoreReady,data],by simp [restoreReady,data],?_⟩
  cases h : SmallDivisor.cancel xs ys with
  | none =>
    have hh := (SmallDivisor.cancel_none xs ys).mp h
    simp [restoreReady,data,hh]
  | some zs =>
    have hh := SmallDivisor.cancel_some xs ys zs h
    have hn : ¬ xs.length < ys.length := by omega
    simp [restoreReady,data,hn,show xs.length-ys.length = zs.length by omega]

#print axioms restoreLoop_eval
#print axioms cancelCommand_eval
#print axioms cancelCommand_refines
#print axioms loop_eval
#print axioms pairCommand_eval
end GIR.Complexity.UnaryCancelMachine
