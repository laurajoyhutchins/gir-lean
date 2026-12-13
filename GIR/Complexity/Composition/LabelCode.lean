import GIR.Complexity.Composition.ContractMachine
import Mathlib.Logic.Equiv.Fin.Basic

/-! Assign contiguous label intervals by fragment composition. No Fintype
enumeration or classical equivalence is used to construct these codes. -/
namespace Groundwork.TM
open Turing

/-- A data-valued, bidirectional numbering of a finite label type. -/
structure LabelCode (Λ : Type) where
  count : Nat
  equiv : Λ ≃ Fin count

namespace LabelCode

def unit : LabelCode Unit where
  count := 1
  equiv :=
    { toFun := fun _ => 0
      invFun := fun _ => ()
      left_inv := by intro x; cases x; rfl
      right_inv := by intro i; apply Fin.ext; omega }

def sum {A B : Type} (a : LabelCode A) (b : LabelCode B) :
    LabelCode (A ⊕ B) :=
  ⟨a.count + b.count, (Equiv.sumCongr a.equiv b.equiv).trans finSumFinEquiv⟩

def move : LabelCode MvL where
  count := 2
  equiv :=
    { toFun := fun x => match x with | .start => 0 | .loop => 1
      invFun := fun i => if i.val = 0 then .start else .loop
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }

/-- Convert a nonempty label interval to the frozen program's max-plus-one
convention. Only the entry label is required to prove positivity. -/
def positive {A : Type} (a : LabelCode A) (entry : A) :
    A ≃ Fin (a.count - 1 + 1) :=
  a.equiv.trans (finCongr (by have h := (a.equiv entry).isLt; omega))

variable {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}

def seq {P Q : Frag Γ σ} (p : LabelCode P.Λ) (q : LabelCode Q.Λ) :
    LabelCode (P.seq Q).Λ := sum p q

def branch {P Q : Frag Γ σ} (head : TM2.Stmt Γ Bool σ)
    (p : LabelCode P.Λ) (q : LabelCode Q.Λ) :
    LabelCode (Frag.branch head P Q).Λ := sum unit (sum p q)

def loop {B : Frag Γ σ} (head : TM2.Stmt Γ Unit σ) (b : LabelCode B.Λ) :
    LabelCode (Frag.loop head B).Λ := sum unit b

def ofStmt (q : TM2.Stmt Γ Empty σ) : LabelCode (Frag.ofStmt q).Λ := unit

def io {P : Fr} (p : LabelCode P.Λ) : LabelCode P.io.Λ := p

def dup : LabelCode dupF.Λ := sum (sum move move) move

def prologue : LabelCode Host.prologue.Λ :=
  sum (sum (sum unit unit) unit) (sum unit unit)

def output : LabelCode WordOutput.output.Λ :=
  sum (sum unit unit) (sum unit unit)

/-- The label tree of the existing result host, using exactly its original
sequence, loop and I/O lifting constructors. -/
def resultHost {Pi Ps Po Pr : Fr} (i : LabelCode Pi.Λ) (s : LabelCode Ps.Λ)
    (o : LabelCode Po.Λ) (r : LabelCode Pr.Λ) :
    LabelCode (ResultHost.prog Pi Ps Po Pr).Λ :=
  sum (sum (sum (sum prologue (sum i (sum dup o)))
    (sum unit (sum s (sum dup o)))) r) unit

def program (H : Host.FrIO) (code : LabelCode H.Λ) :
    GIR.Contract.V1.Program :=
  ContractMachine.numberedConstructive H (code.positive H.entry)

theorem program_halts (H : Host.FrIO) (code : LabelCode H.Λ)
    (x y : List Bool) (t : Nat)
    (h : H.Within (withIO x (st [] [] [] [])) t (withIO y (st [] [] [] []))) :
    GIR.Contract.V1.HaltsWithin (program H code) x y t :=
  ContractMachine.halts_within_constructive H (code.positive H.entry) x y t h

end LabelCode
end Groundwork.TM
