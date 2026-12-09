import GIR.Complexity.Machine.ProducerLocalCheckExecution
import GIR.Complexity.Machine.ProducerServiceComposition

/-! Actual assignmentGuard for the arithmetic producer. All five source
archives are retained: membership, live assignment path, selected static
selector archive, eta path and gamma path. The dense truth word is left
at stack 3 for arithmetic. Its lifetime extends past the guard and
must therefore be outside the arithmetic row reset. -/
namespace GIR.Complexity.ProducerAssignmentGuard
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open ProducerControl

abbrev Data := State 16 20
abbrev Code := Cmd 16 20

def ports : Ports 16 20 := ⟨13,14,12,15,0,1,3⟩
def workPorts : List (Fin 20) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def clearWords : List (Fin 20) → Code
  | [] => .base .skip
  | i::is => .seq (.call (StackRoutines.clearProgram i 13 14)) (clearWords is)

def clearWork : Code := clearWords workPorts
def copy (src dst : Fin 20) : Code := copyWord ports src dst 12

def expandRegs : Fin 4 → Fin 16 := Fin.castAdd 12
def expandStacks : Fin 3 → Fin 20 := ![0,1,3]
def checkRegs : Fin 16 → Fin 16 := id
def checkStacks : Fin 15 → Fin 20 := Fin.castAdd 5
theorem expandRegs_inj : Function.Injective expandRegs := Fin.castAdd_injective 4 12
theorem expandStacks_inj : Function.Injective expandStacks := by decide
theorem checkStacks_inj : Function.Injective checkStacks := Fin.castAdd_injective 15 5

def expand : Code := liftCommand ProducerAssignmentWord.command 0 2 expandRegs expandStacks
def checks : Code := liftCommand ProducerLocalCheckLoop.command 11 3 checkRegs checkStacks

/-- Sources are external, read-only, and never generated from a
mathematical callback. The inner guard sees precisely the current
assignment path and the currently selected advice pair. -/
def copyInputs : Code :=
  seqs [copy 15 0,copy 16 1,copy 17 11,copy 18 13,copy 19 14]

def command : Code :=
  seqs [clearWork,copyInputs,expand,checks]

def assignmentGuard {R S : Nat} (rs : Fin 16 → Fin R) (st : Fin 20 → Fin S) : Cmd R S :=
  liftCommand command 15 3 rs st

def acceptedAt {R : Nat} (rs : Fin 16 → Fin R) : Fin R := rs 11

/-- The arithmetic stage is not evaluated for a rejected assignment.
The exact command is the assignment branch used in the convergence
producer: guard; if accepted then physical factor/product/sum else skip. -/
def visitAssignment {R S : Nat} (rs : Fin 16 → Fin R) (st : Fin 20 → Fin S)
    (arithmetic : Cmd R S) : Cmd R S :=
  .seq (assignmentGuard rs st) (.ite (acceptedAt rs) arithmetic (.base .skip))

/-- A measured guard witness carries the actual local-check Boolean and
the dense assignment used by the factor and retrieval services. -/
def GuardResult {R S : Nat} (rs : Fin 16 → Fin R) (st : Fin 20 → Fin S)
    (B : Nat) (truth : List Bool) (ok : Bool) (d : State R S)
    (A : State R S → Prop) : Prop :=
  ∃ t e, t ≤ B ∧ Eval (assignmentGuard rs st) t d e ∧
    e.regs (acceptedAt rs) = ok ∧ e.stacks (st 3) = truth ∧ A e

/-- This is the arithmetic linkage contract, not an assumption of
execution of the whole assignment callback. The arithmetic witness
is used only after a real guard run and only if that run accepts. -/
theorem visitAssignment_eval {R S : Nat} (rs : Fin 16 → Fin R) (st : Fin 20 → Fin S)
    (arith : Cmd R S) (G B : Nat) (truth : List Bool) (ok : Bool)
    (d : State R S) (A Q : State R S → Prop)
    (hguard : GuardResult rs st G truth ok d A)
    (harith : ∀ e, A e → e.stacks (st 3) = truth → ok = true →
      ∃ t next, t ≤ B ∧ Eval arith t e next ∧ Q next)
    (hreject : ∀ e, A e → ok = false → Q e) :
    ∃ t next, t ≤ G+B+1 ∧ Eval (visitAssignment rs st arith) t d next ∧ Q next := by
  obtain ⟨u,e,hu,he,hflag,htruth,hA⟩ := hguard
  cases ok with
  | false =>
    have hg : Eval (.ite (acceptedAt rs) arith (.base .skip)) 1 e e :=
      .ite_false hflag (.base (.skip _))
    exact ⟨u+1,e,by omega,he.seq hg,hreject e hA rfl⟩
  | true =>
    obtain ⟨v,next,hv,hf,hQ⟩ := harith e hA htruth rfl
    have hg : Eval (.ite (acceptedAt rs) arith (.base .skip)) (v+1) e next :=
      .ite_true hflag hf
    exact ⟨u+(v+1),next,by omega,he.seq hg,hQ⟩

#print axioms visitAssignment_eval
end GIR.Complexity.ProducerAssignmentGuard
