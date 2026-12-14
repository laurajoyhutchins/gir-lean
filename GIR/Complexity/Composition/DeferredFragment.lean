import ToTuring.TM.Ops
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-! A staging representation for extraction. Finiteness data is delayed until
the caller actually needs the enumeration, while entry and transition code
remain executable. Each constructor forces to exactly the original Frag
constructor. No new machine semantics or proof assumptions. -/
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

def dup : LabelCode dupF.Λ := sum (sum move move) move

def swapCode : LabelCode swapF.Λ := sum (sum (sum move move) move) move

def consCode : LabelCode consF.Λ :=
  sum (sum (sum (sum (sum move move) unit) move) move) unit

def unconsCode : LabelCode unconsF.Λ :=
  sum (sum (sum (sum (sum unit move) move) unit) move) move

end LabelCode

variable {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}

structure DeferredFrag (Γ : K → Type) (σ : Type) [DecidableEq K] where
  Λ : Type
  finiteLabels : Unit → Fintype Λ
  /-- Constructive interval numbering, when supplied by the fragment's producer.
  Delay it independently of execution and of the original Fintype enumeration. -/
  numbering : Unit → Option (LabelCode Λ) := fun _ => none
  entry : Λ
  m : Λ → TM2.Stmt Γ Λ σ
  /-- Fused execution of one placed statement, without rebuilding its syntax. -/
  execute : Λ → σ → (∀ k, List (Γ k)) → TM2.Cfg Γ Λ σ
  /-- Exact agreement with the original statement interpreter. -/
  execute_eq : ∀ l v S, execute l v S = TM2.stepAux (m l) v S

namespace DeferredFrag

omit [DecidableEq K] in
private theorem frag_eq_same {L : Type} (f g : Fintype L) (e : L)
    (m n : L → TM2.Stmt Γ L σ) (h : ∀ l, m l = n l) :
    ({ Λ := L, fin := f, entry := e, m := m } : Frag Γ σ) =
      { Λ := L, fin := g, entry := e, m := n } := by
  rw [Subsingleton.elim f g, funext h]

def force (P : DeferredFrag Γ σ) : Frag Γ σ where
  Λ := P.Λ
  fin := P.finiteLabels ()
  entry := P.entry
  m := P.m

def ofFrag (P : Frag Γ σ) : DeferredFrag Γ σ :=
  { Λ := P.Λ, finiteLabels := fun _ => P.fin, entry := P.entry, m := P.m,
    execute := fun l => TM2.stepAux (P.m l), execute_eq := fun _ _ _ => rfl }

@[simp] theorem force_ofFrag (P : Frag Γ σ) : (ofFrag P).force = P := by
  cases P
  rfl

/-- Supply a verified code for a primitive or legacy fragment; no choice-based
numbering is inferred at the compatibility boundary. -/
def ofCodedFrag (P : Frag Γ σ) (code : Unit → LabelCode P.Λ) : DeferredFrag Γ σ :=
  { ofFrag P with numbering := fun _ => some (code ()) }

@[simp] theorem force_ofCodedFrag (P : Frag Γ σ) (code : Unit → LabelCode P.Λ) :
    (ofCodedFrag P code).force = P := by
  cases P
  rfl

def seq (P Q : DeferredFrag Γ σ) : DeferredFrag Γ σ where
  Λ := P.Λ ⊕ Q.Λ
  finiteLabels := fun _ =>
    letI : Fintype P.Λ := P.finiteLabels ()
    letI : Fintype Q.Λ := Q.finiteLabels ()
    inferInstance
  numbering := fun _ => do
    let p ← P.numbering ()
    let q ← Q.numbering ()
    pure (LabelCode.sum p q)
  entry := .inl P.entry
  m
    | .inl l => place Sum.inl (some (.inr Q.entry)) (P.m l)
    | .inr l => place Sum.inr none (Q.m l)
  execute
    | .inl l, v, S => placeCfg Sum.inl (some (.inr Q.entry)) (P.execute l v S)
    | .inr l, v, S => placeCfg Sum.inr none (Q.execute l v S)
  execute_eq := by
    intro l v S
    cases l <;> simp only [P.execute_eq, Q.execute_eq, stepAux_place]

@[simp] theorem force_seq (P Q : DeferredFrag Γ σ) :
    (P.seq Q).force = P.force.seq Q.force := by
  cases P
  cases Q
  unfold seq force Frag.seq
  apply frag_eq_same
  intro l
  cases l <;> rfl

def ofStmt (q : TM2.Stmt Γ Empty σ) : DeferredFrag Γ σ where
  Λ := Unit
  finiteLabels := fun _ => inferInstance
  numbering := fun _ => some LabelCode.unit
  entry := ()
  m _ := place Empty.elim none q
  execute _ v S := placeCfg Empty.elim none (TM2.stepAux q v S)
  execute_eq := by intro l v S; rw [stepAux_place]

@[simp] theorem force_ofStmt (q : TM2.Stmt Γ Empty σ) :
    (ofStmt q).force = Frag.ofStmt q := rfl

def branch (q : TM2.Stmt Γ Bool σ) (P Q : DeferredFrag Γ σ) : DeferredFrag Γ σ where
  Λ := Unit ⊕ (P.Λ ⊕ Q.Λ)
  finiteLabels := fun _ =>
    letI : Fintype P.Λ := P.finiteLabels ()
    letI : Fintype Q.Λ := Q.finiteLabels ()
    inferInstance
  numbering := fun _ => do
    let p ← P.numbering ()
    let q ← Q.numbering ()
    pure (LabelCode.sum LabelCode.unit (LabelCode.sum p q))
  entry := .inl ()
  m
    | .inl _ => place (fun b : Bool => if b then .inr (.inl P.entry) else .inr (.inr Q.entry)) none q
    | .inr (.inl l) => place (fun l => .inr (.inl l)) none (P.m l)
    | .inr (.inr l) => place (fun l => .inr (.inr l)) none (Q.m l)
  execute
    | .inl _, v, S => placeCfg (fun b : Bool => if b then .inr (.inl P.entry) else .inr (.inr Q.entry)) none (TM2.stepAux q v S)
    | .inr (.inl l), v, S => placeCfg (fun l => .inr (.inl l)) none (P.execute l v S)
    | .inr (.inr l), v, S => placeCfg (fun l => .inr (.inr l)) none (Q.execute l v S)
  execute_eq := by
    intro l v S
    rcases l with l | (l | l) <;> simp only [P.execute_eq, Q.execute_eq, stepAux_place]

@[simp] theorem force_branch (q : TM2.Stmt Γ Bool σ) (P Q : DeferredFrag Γ σ) :
    (branch q P Q).force = Frag.branch q P.force Q.force := by
  cases P
  cases Q
  unfold branch force Frag.branch
  apply frag_eq_same
  intro l
  rcases l with l | (l | l) <;> rfl

def loop (q : TM2.Stmt Γ Unit σ) (B : DeferredFrag Γ σ) : DeferredFrag Γ σ where
  Λ := Unit ⊕ B.Λ
  finiteLabels := fun _ =>
    letI : Fintype B.Λ := B.finiteLabels ()
    inferInstance
  numbering := fun _ => (B.numbering ()).map (LabelCode.sum LabelCode.unit)
  entry := .inl ()
  m
    | .inl _ => place (fun _ => .inr B.entry) none q
    | .inr l => place Sum.inr (some (.inl ())) (B.m l)
  execute
    | .inl _, v, S => placeCfg (fun _ => .inr B.entry) none (TM2.stepAux q v S)
    | .inr l, v, S => placeCfg Sum.inr (some (.inl ())) (B.execute l v S)
  execute_eq := by
    intro l v S
    cases l <;> simp only [B.execute_eq, stepAux_place]

@[simp] theorem force_loop (q : TM2.Stmt Γ Unit σ) (B : DeferredFrag Γ σ) :
    (loop q B).force = Frag.loop q B.force := by
  cases B
  unfold loop force Frag.loop
  apply frag_eq_same
  intro l
  cases l <;> rfl

/-- The transition function does not depend on the enumeration or reconstruct
    the placed syntax of a composed statement. -/
def step (P : DeferredFrag Γ σ) : TM2.Cfg Γ P.Λ σ → Option (TM2.Cfg Γ P.Λ σ) :=
  fun c => c.l.map fun l => P.execute l c.var c.stk

theorem step_force (P : DeferredFrag Γ σ) :
    P.step = TM2.step P.force.m := by
  funext c
  rcases c with ⟨l,v,S⟩
  cases l <;> simp [step, force, TM2.step, P.execute_eq]

end DeferredFrag
end Groundwork.TM
