import GIR.Complexity.Asymptotics.CoarseSimulationArithmetic
import GIR.Complexity.Asymptotics.UniformGrowth
import OAI.Algorithms.SubexponentialSAT.StructuredCalls

/-! Coarse simulation via the existing finite Boolean-stack language.

A macro is a *fixed* command, not an arbitrary Lean function or unit-cost
unbounded instruction. A successful macro run contains measured Eval
witnesses at every invocation. The invariant/resource proofs must supply
those witnesses, and count the actual invocations, before this theorem
can be applied to GIR. Guards and final halt are charged explicitly. -/
namespace GIR.Complexity.CoarseSimulation

open OAI.Algorithms.SubexponentialSAT
open StructuredCalls

/-- Static macro partition of the existing executable syntax. -/
inductive MacroCmd (r s : Nat) where
  | skip
  | block (code : Cmd r s)
  | seq (first second : MacroCmd r s)
  | ite (test : Fin r) (yes no : MacroCmd r s)
  | while (test : Fin r) (body : MacroCmd r s)

namespace MacroCmd

def lower {r s : Nat} : MacroCmd r s → Cmd r s
  | .skip => .base .skip
  | .block code => code
  | .seq a b => .seq (lower a) (lower b)
  | .ite test a b => .ite test (lower a) (lower b)
  | .while test body => .while test (lower body)

/-- v counts invocations and guards; t counts the actual native steps.
Local allowances apply separately to every invocation, including those
inside loops, with no premise about the desired global runtime. -/
inductive Run {r s : Nat} (P : Nat) :
    MacroCmd r s → Nat → Nat → State r s → State r s → Prop
  | skip (a) : Run P .skip 0 0 a a
  | block {code t a b} (h : Eval code t a b) (ht : t ≤ P) :
      Run P (.block code) 1 t a b
  | seq {x y v w t u a b c}
      (hx : Run P x v t a b) (hy : Run P y w u b c) :
      Run P (.seq x y) (v+w) (t+u) a c
  | ite_true {test yes no v t a b} (hg : a.regs test = true)
      (h : Run P yes v t a b) :
      Run P (.ite test yes no) (v+1) (t+1) a b
  | ite_false {test yes no v t a b} (hg : a.regs test = false)
      (h : Run P no v t a b) :
      Run P (.ite test yes no) (v+1) (t+1) a b
  | while_false {test body a} (hg : a.regs test = false) :
      Run P (.while test body) 1 1 a a
  | while_true {test body v w t u a b c} (hg : a.regs test = true)
      (hb : Run P body v t a b)
      (hw : Run P (.while test body) w u b c) :
      Run P (.while test body) (v+w+1) (t+u+1) a c

/-- Erasing the macro partition gives the actual original command trace. -/
theorem Run.eval {r s P v t : Nat} {c : MacroCmd r s} {a b : State r s}
    (h : Run P c v t a b) : Eval c.lower t a b := by
  induction h with
  | skip a => exact .base (.skip a)
  | block h _ => exact h
  | seq _ _ ihx ihy => exact .seq ihx ihy
  | ite_true hg _ ih => exact .ite_true hg ih
  | ite_false hg _ ih => exact .ite_false hg ih
  | while_false hg => exact .while_false hg
  | while_true hg _ _ ihb ihw => exact .while_true hg ihb ihw

theorem Run.time_le {r s P v t : Nat} {c : MacroCmd r s} {a b : State r s}
    (h : Run P c v t a b) (hP : 1 ≤ P) : t ≤ v*P := by
  induction h with
  | skip a => simp
  | block h ht => simpa only [Nat.one_mul] using ht
  | seq _ _ ihx ihy =>
    rw [Nat.add_mul]
    exact Nat.add_le_add ihx ihy
  | ite_true _ _ ih =>
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ih hP
  | ite_false _ _ ih =>
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ih hP
  | while_false hg => simpa only [Nat.one_mul] using hP
  | while_true _ _ _ ihb ihw =>
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add ihb ihw) hP

/-- The bound is on a real fixed finite tape execution, not on evaluation
of the macro syntax by Lean's runtime. The compiler overhead depends
only on the static command and the fixed input/output ports. -/
theorem Run.primitive_polynomial {r s C d X v t : Nat}
    {c : MacroCmd r s} {a b : State r s}
    (h : Run (localAllowance C d X) c v t a b) (hX : 1 ≤ X)
    (input output : Fin s) :
    let p := compiled c.lower input output
    Computation.RunsIn (BitProgram.primitive p).step
      ((BitProgram.primitiveOverhead p*(C+2))*(X+v)^(d+1))
      (BitProgram.primitiveCfg p (a.withPC (some p.entry)))
      (BitProgram.primitiveCfg p (b.withPC none)) := by
  let p := compiled c.lower input output
  have hP : 1 ≤ localAllowance C d X := by unfold localAllowance; omega
  have ht := h.time_le hP
  have hbound : t+1 ≤ (C+2)*(X+v)^(d+1) :=
    (Nat.add_le_add_right ht 1).trans (macro_cost_le C d X v hX)
  have hrun := StructuredCalls.primitive_execution h.eval input output
  apply Computation.RunsIn.mono hrun
  change BitProgram.primitiveOverhead p*(t+1) ≤
    (BitProgram.primitiveOverhead p*(C+2))*(X+v)^(d+1)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hbound

end MacroCmd

/-- Fixed multiplier closure of the existing integer o(n) definition. -/
theorem scale_sublinear (k : Nat) {H : Nat → Nat} (hH : SublinearExponent H) :
    SublinearExponent (fun n => H n*k) := by
  intro q
  obtain ⟨N,hN⟩ := hH (q*k)
  refine ⟨N,fun n hn => ?_⟩
  calc
    q*(H n*k) = (q*k)*H n := by ac_rfl
    _ ≤ n := hN n hn

/-- Uniform simulation on a single fixed macro partition. An admitted run
must provide actual measured block invocations on the same input/output
states and a bound on the sum of its resource dimension and visit count.
X can be n+L+S+B+1; the theorem does not assume these quantities for GIR.
No parameter-dependent machine or external stream generator is supplied. -/
theorem uniform_primitive {r s : Nat} (c : MacroCmd r s) (input output : Fin s)
    (C d A p : Nat) (H : Nat → Nat) (hH : SublinearExponent H)
    (start finish : Nat → List Bool → State r s)
    (h : ∀ n (w : List Bool), ∃ X v t : Nat,
      1 ≤ X ∧ MacroCmd.Run (localAllowance C d X) c v t (start n w) (finish n w) ∧
      X+v ≤ A*(n+w.length+1)^p*2^(H n)) :
    ∃ K e : Nat, ∃ G : Nat → Nat, SublinearExponent G ∧
      ∀ n (w : List Bool),
        let machine := compiled c.lower input output
        Computation.RunsIn (BitProgram.primitive machine).step
          (K*(n+w.length+1)^e*2^(G n))
          (BitProgram.primitiveCfg machine ((start n w).withPC (some machine.entry)))
          (BitProgram.primitiveCfg machine ((finish n w).withPC none)) := by
  let machine := compiled c.lower input output
  let K := BitProgram.primitiveOverhead machine*(C+2)
  refine ⟨K*A^(d+1),p*(d+1),fun n => H n*(d+1),scale_sublinear (d+1) hH,?_⟩
  intro n w
  obtain ⟨X,v,t,hX,hr,hR⟩ := h n w
  have hrun := hr.primitive_polynomial hX input output
  exact Computation.RunsIn.mono hrun
    (polynomial_lift K (X+v) A (n+w.length+1) p (H n) (d+1) hR)

#print axioms MacroCmd.Run.eval
#print axioms MacroCmd.Run.time_le
#print axioms MacroCmd.Run.primitive_polynomial
#print axioms scale_sublinear
#print axioms uniform_primitive
end GIR.Complexity.CoarseSimulation
