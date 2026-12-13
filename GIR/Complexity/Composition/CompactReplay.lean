import Mathlib.Computability.TuringMachine.Computable

/-! Optional host optimization for finite Boolean-stack replay. Materialize
only the finite map of stack pointers, preserving Mathlib's exact TM2 step. -/
namespace GIR.Complexity.CompactReplay
open Turing
variable {n : Nat} {Λ σ : Type}

abbrev Configuration (n : Nat) (Λ σ : Type) :=
  TM2.Cfg (fun _ : Fin n => Bool) Λ σ

def compact (c : Configuration n Λ σ) : Configuration n Λ σ :=
  let cells := Vector.ofFn c.stk
  { c with stk := fun i => cells[i] }

@[simp] theorem compact_eq (c : Configuration n Λ σ) : compact c = c := by
  cases c
  simp [compact]

def compactStep (m : Λ → TM2.Stmt (fun _ : Fin n => Bool) Λ σ)
    (c : Configuration n Λ σ) : Option (Configuration n Λ σ) :=
  (TM2.step m c).map compact

@[simp] theorem compactStep_eq (m : Λ → TM2.Stmt (fun _ : Fin n => Bool) Λ σ)
    (c : Configuration n Λ σ) : compactStep m c = TM2.step m c := by
  cases h : TM2.step m c <;> simp [compactStep, h]

#print axioms compact_eq
#print axioms compactStep_eq
end GIR.Complexity.CompactReplay
