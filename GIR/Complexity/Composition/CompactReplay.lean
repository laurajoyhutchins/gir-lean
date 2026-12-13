import GIR.Complexity.Composition.FiniteReplay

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
/-- The optional replay driver changes only the representation of the finite
stack map; it counts exactly the same transitions as the reference driver. -/
def runFromCompact (P : GIR.Contract.V1.Program) :
    Nat → FiniteReplay.Configuration P → Nat → Option (Nat × GIR.Contract.V1.Word)
  | 0, c, steps =>
    if c.l.isNone then some (steps, c.stk P.outputStack) else none
  | fuel + 1, c, steps =>
    if c.l.isNone then some (steps, c.stk P.outputStack)
    else
      match compactStep P.m c with
      | none => none
      | some next => runFromCompact P fuel next (steps + 1)

theorem runFromCompact_eq (P : GIR.Contract.V1.Program) (fuel : Nat)
    (c : FiniteReplay.Configuration P) (steps : Nat) :
    runFromCompact P fuel c steps = FiniteReplay.runFrom P fuel c steps := by
  induction fuel generalizing c steps with
  | zero => rfl
  | succ fuel ih =>
    simp only [runFromCompact, FiniteReplay.runFrom, compactStep_eq, ih]
    rfl

def runCompact (P : GIR.Contract.V1.Program) (input : GIR.Contract.V1.Word)
    (fuel : Nat) : Option (Nat × GIR.Contract.V1.Word) :=
  runFromCompact P fuel (initList P.toFinTM2 input) 0

theorem runCompact_eq (P : GIR.Contract.V1.Program) (input : GIR.Contract.V1.Word)
    (fuel : Nat) : runCompact P input fuel = FiniteReplay.run P input fuel :=
  runFromCompact_eq P fuel _ 0

#print axioms runFromCompact_eq
#print axioms runCompact_eq

end GIR.Complexity.CompactReplay
