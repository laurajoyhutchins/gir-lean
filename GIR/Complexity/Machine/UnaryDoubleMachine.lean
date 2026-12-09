import GIR.Complexity.Machine.UnaryCancelMachine

/-! A finite-stack remainder update. Preserve the divisor, double the unary
remainder using the scratch stack, and append the next input bit. -/
namespace GIR.Complexity.UnaryDoubleMachine
open OAI.Algorithms.SubexponentialSAT.StructuredProgram
open OAI.Algorithms.SubexponentialSAT.BitProgram
open GIR.Complexity.UnaryCancelMachine (Data Code data)

private theorem state_eq (a b : Data) (hr : ∀ i, a.regs i = b.regs i)
    (hs : ∀ i, a.stacks i = b.stacks i) : a = b := by
  cases a; cases b
  simp only [State.mk.injEq]
  exact ⟨funext hr,funext hs⟩

private theorem reg_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
private theorem stack_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

/-- Register 3 stores the incoming dividend bit throughout both passes. -/
def firstReady (aux bit : Bool) (x y z : Nat) : Data :=
  data (fun i => if i = 2 then aux else if i = 3 then bit else decide (0 < x))
    (x-1) y z

def secondReady (aux bit : Bool) (x y z : Nat) : Data :=
  data (fun i => if i = 2 then aux else if i = 3 then bit else decide (0 < z))
    x y (z-1)

def firstBody : Code := .seq (.atom (.push 2 0)) (.atom (.pop 0 0 1))
def secondBody : Code := .seq (.atom (.push 0 0))
  (.seq (.atom (.push 0 0)) (.atom (.pop 2 0 1)))

private theorem firstPop (regs : Fin 4 → Bool) (x y z : Nat) :
    Eval (.atom (.pop 0 0 1)) 1 (data regs x y z) (firstReady (regs 2) (regs 3) x y z) := by
  let a := (Atom.pop 0 0 1 : Atom 4 3).eval (data regs x y z)
  have he : Eval (.atom (.pop 0 0 1)) 1 (data regs x y z) a := .atom _ _
  have h : a = firstReady (regs 2) (regs 3) x y z := by
    apply state_eq
    · intro i; rcases reg_cases i with rfl|rfl|rfl|rfl <;> cases x <;>
        simp [a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,data,firstReady,List.replicate_succ,Function.update]
    · intro i; rcases stack_cases i with rfl|rfl|rfl <;> cases x <;>
        simp [a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,data,firstReady,List.replicate_succ,Function.update]
  rwa [h] at he

private theorem secondPop (regs : Fin 4 → Bool) (x y z : Nat) :
    Eval (.atom (.pop 2 0 1)) 1 (data regs x y z) (secondReady (regs 2) (regs 3) x y z) := by
  let a := (Atom.pop 2 0 1 : Atom 4 3).eval (data regs x y z)
  have he : Eval (.atom (.pop 2 0 1)) 1 (data regs x y z) a := .atom _ _
  have h : a = secondReady (regs 2) (regs 3) x y z := by
    apply state_eq
    · intro i; rcases reg_cases i with rfl|rfl|rfl|rfl <;> cases z <;>
        simp [a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,data,secondReady,List.replicate_succ,Function.update]
    · intro i; rcases stack_cases i with rfl|rfl|rfl <;> cases z <;>
        simp [a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,data,secondReady,List.replicate_succ,Function.update]
  rwa [h] at he

private theorem firstBody_eval (aux bit : Bool) (x y z : Nat) :
    Eval firstBody 2 (firstReady aux bit (x+1) y z) (firstReady aux bit x y (z+1)) := by
  let a := (Atom.push 2 0 : Atom 4 3).eval (firstReady aux bit (x+1) y z)
  have ha : a = data a.regs x y (z+1) := by
    apply state_eq a (data a.regs x y (z+1)) (fun _ => rfl)
    intro i; rcases stack_cases i with rfl|rfl|rfl <;>
      simp [a,Atom.eval,Atom.instr,State.ofCfg,execInstr,data,firstReady,List.replicate_succ,Function.update]
  have h := firstPop a.regs x y (z+1)
  rw [← ha] at h
  have h2 : a.regs 2 = aux := rfl
  have h3 : a.regs 3 = bit := rfl
  rw [h2,h3] at h
  exact .seq (.atom _ _) h

private theorem secondBody_eval (aux bit : Bool) (x y z : Nat) :
    Eval secondBody 3 (secondReady aux bit x y (z+1)) (secondReady aux bit (x+2) y z) := by
  let a := (Atom.push 0 0 : Atom 4 3).eval (secondReady aux bit x y (z+1))
  let b := (Atom.push 0 0 : Atom 4 3).eval a
  have hb : b = data b.regs (x+2) y z := by
    apply state_eq b (data b.regs (x+2) y z) (fun _ => rfl)
    intro i; rcases stack_cases i with rfl|rfl|rfl <;>
      simp [b,a,Atom.eval,Atom.instr,State.ofCfg,execInstr,data,secondReady,List.replicate_succ,Function.update]
  have h := secondPop b.regs (x+2) y z
  rw [← hb] at h
  have h2 : b.regs 2 = aux := rfl
  have h3 : b.regs 3 = bit := rfl
  rw [h2,h3] at h
  exact .seq (.atom _ _) (.seq (.atom _ _) h)

theorem firstLoop_eval (aux bit : Bool) (x y z : Nat) :
    Eval (.while 1 firstBody) (3*x+1) (firstReady aux bit x y z)
      (firstReady aux bit 0 y (z+x)) := by
  induction x generalizing z with
  | zero => simpa using (Eval.while_false (body:=firstBody) (a:=firstReady aux bit 0 y z) (test:=1) rfl)
  | succ x ih =>
    have h := Eval.while_true (by simp [firstReady,data]) (firstBody_eval aux bit x y z) (ih (z+1))
    rw [show 3*(x+1)+1 = 2+(3*x+1)+1 by omega,show z+(x+1) = z+1+x by omega]
    exact h

theorem secondLoop_eval (aux bit : Bool) (x y z : Nat) :
    Eval (.while 1 secondBody) (4*z+1) (secondReady aux bit x y z)
      (secondReady aux bit (x+2*z) y 0) := by
  induction z generalizing x with
  | zero => simpa using (Eval.while_false (body:=secondBody) (a:=secondReady aux bit x y 0) (test:=1) rfl)
  | succ z ih =>
    have h := Eval.while_true (by simp [secondReady,data]) (secondBody_eval aux bit x y z) (ih (x+2))
    rw [show 4*(z+1)+1 = 3+(4*z+1)+1 by omega,show x+2*(z+1) = x+2+2*z by omega]
    exact h

def doubleCommand : Code := .seq (.atom (.pop 0 0 1))
  (.seq (.while 1 firstBody) (.seq (.atom (.pop 2 0 1))
    (.seq (.while 1 secondBody) (.ite 3 (.atom (.push 0 3)) .skip))))

/-- Exact cost and state of the double-and-append command, with a reusable
empty scratch stack and unmodified unary divisor. -/
theorem doubleCommand_eval (regs : Fin 4 → Bool) (x y : Nat) :
    let bit := regs 3
    let out := secondReady (regs 2) bit (2*x) y 0
    Eval doubleCommand (7*x+5+(if bit then 1 else 0)) (data regs x y 0)
      (data out.regs (2*x+(if bit then 1 else 0)) y 0) := by
  dsimp only
  let bit := regs 3
  let aux := regs 2
  let mid := firstReady aux bit 0 y x
  let out := secondReady aux bit (2*x) y 0
  have h1 := firstPop regs x y 0
  have h2 := firstLoop_eval aux bit x y 0
  simp only [Nat.zero_add] at h2
  have h3 := secondPop mid.regs 0 y x
  have hm : data mid.regs 0 y x = mid := rfl
  rw [hm] at h3
  have ha : mid.regs 2 = aux := rfl
  have hb : mid.regs 3 = bit := rfl
  rw [ha,hb] at h3
  have h4 := secondLoop_eval aux bit 0 y x
  simp only [Nat.zero_add] at h4
  have h5 : Eval (.ite 3 (.atom (.push 0 3)) .skip) (1+(if bit then 1 else 0)) out
      (data out.regs (2*x+(if bit then 1 else 0)) y 0) := by
    cases he : bit
    · have ht : out.regs 3 = false := he
      have hh : Eval (.ite 3 (.atom (.push 0 3)) .skip) 1 out out := .ite_false ht (.skip _)
      simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
      exact hh
    · have ht : out.regs 3 = true := he
      let next := (Atom.push 0 3 : Atom 4 3).eval out
      have hn : next = data out.regs (2*x+1) y 0 := by
        apply state_eq next (data out.regs (2*x+1) y 0) (fun _ => rfl)
        intro i; rcases stack_cases i with rfl|rfl|rfl <;>
          simp [next,Atom.eval,Atom.instr,State.ofCfg,execInstr,data,out,secondReady,List.replicate_succ,Function.update,he]
      have hh : Eval (.ite 3 (.atom (.push 0 3)) .skip) 2 out next := .ite_true ht (.atom _ _)
      rw [hn] at hh
      simpa [he] using hh
  change Eval doubleCommand _ _ (data out.regs _ _ _)
  have ht : 7*x+5+(if bit then 1 else 0) = 1+(3*x+1+(1+(4*x+1+(1+(if bit then 1 else 0))))) := by omega
  rw [ht]
  exact .seq h1 (.seq h2 (.seq h3 (.seq h4 h5)))

/-- One long-division digit. Register 3 starts with the dividend bit and
ends with the quotient bit. The divisor and empty scratch are reusable. -/
def digitCommand : Code := .seq doubleCommand GIR.Complexity.UnaryCancelMachine.cancelCommand

theorem digitCommand_eval (regs : Fin 4 → Bool) (x y : Nat) (hxy : x < y) :
    let v := 2*x+(if regs 3 then 1 else 0)
    ∃ t out, t ≤ 19*y+13 ∧ Eval digitCommand t (data regs x y 0) out ∧
      out.regs 3 = decide (y ≤ v) ∧ out.stacks 1 = List.replicate y true ∧
      out.stacks 2 = [] ∧ out.stacks 0 = List.replicate (if v < y then v else v-y) true ∧
      (if v < y then v else v-y) < y := by
  dsimp only
  let v := 2*x+(if regs 3 then 1 else 0)
  let out := secondReady (regs 2) (regs 3) (2*x) y 0
  have hdouble := doubleCommand_eval regs x y
  obtain ⟨t,ht,hcancel⟩ := GIR.Complexity.UnaryCancelMachine.cancelCommand_eval out.regs v y
  have he := Eval.seq hdouble hcancel
  have hv : v < 2*y := by dsimp [v]; split <;> omega
  refine ⟨_,_,?_,he,?_,?_,?_,?_,?_⟩
  · split <;> omega
  · change (!decide (v < y)) = decide (y ≤ v)
    by_cases h : v < y
    · simp [h, show ¬ y ≤ v by omega]
    · simp [h, show y ≤ v by omega]
  · simp [GIR.Complexity.UnaryCancelMachine.restoreReady,data]
  · simp [GIR.Complexity.UnaryCancelMachine.restoreReady,data]
  · rfl
  · change (if v < y then v else v-y) < y
    split <;> omega

/-- The machine digit agrees with the source long-division step, including
failure to subtract. The remainder invariant is maintained for the next bit. -/
theorem digitCommand_refines (regs : Fin 4 → Bool) (r den : List Unit)
    (hr : r.length < den.length) :
    let v := GIR.Complexity.SmallDivisor.twicePlus (regs 3) r
    ∃ t out, t ≤ 19*den.length+13 ∧
      Eval digitCommand t (data regs r.length den.length 0) out ∧
      out.stacks 1 = List.replicate den.length true ∧ out.stacks 2 = [] ∧
      (match GIR.Complexity.SmallDivisor.cancel v den with
      | none => out.regs 3 = false ∧ out.stacks 0 = List.replicate v.length true ∧ v.length < den.length
      | some rem => out.regs 3 = true ∧ out.stacks 0 = List.replicate rem.length true ∧ rem.length < den.length) := by
  dsimp only
  let v := GIR.Complexity.SmallDivisor.twicePlus (regs 3) r
  have hv : v.length = 2*r.length+(if regs 3 then 1 else 0) := by
    rw [GIR.Complexity.SmallDivisor.twicePlus_length]
    omega
  obtain ⟨t,out,ht,he,hbit,hden,hscratch,hrem,hbound⟩ := digitCommand_eval regs r.length den.length hr
  rw [← hv] at hbit hrem hbound
  refine ⟨t,out,ht,he,hden,hscratch,?_⟩
  cases hc : GIR.Complexity.SmallDivisor.cancel v den with
  | none =>
    have hn := (GIR.Complexity.SmallDivisor.cancel_none v den).mp hc
    have hnot : ¬ den.length ≤ v.length := by omega
    simp [hn,hnot] at hbit hrem
    exact ⟨hbit,hrem,hn⟩
  | some rem =>
    have hh := GIR.Complexity.SmallDivisor.cancel_some v den rem hc
    have hn : ¬ v.length < den.length := by omega
    have hy : den.length ≤ v.length := by omega
    simp [hn,hy,show v.length-den.length = rem.length by omega] at hbit hrem hbound
    exact ⟨hbit,hrem,hbound⟩

#print axioms digitCommand_eval
#print axioms digitCommand_refines
#print axioms firstLoop_eval
#print axioms secondLoop_eval
#print axioms doubleCommand_eval
end GIR.Complexity.UnaryDoubleMachine
