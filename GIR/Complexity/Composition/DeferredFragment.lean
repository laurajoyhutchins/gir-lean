import ToTuring.TM.Frag

/-! A staging representation for extraction. Finiteness data is delayed until
the caller actually needs the enumeration, while entry and transition code
remain executable. Each constructor forces to exactly the original Frag
constructor. No new machine semantics or proof assumptions. -/
namespace Groundwork.TM

open Turing

variable {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}

structure DeferredFrag (Γ : K → Type) (σ : Type) where
  Λ : Type
  finiteLabels : Unit → Fintype Λ
  entry : Λ
  m : Λ → TM2.Stmt Γ Λ σ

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
  ⟨P.Λ, fun _ => P.fin, P.entry, P.m⟩

omit [DecidableEq K] in
@[simp] theorem force_ofFrag (P : Frag Γ σ) : (ofFrag P).force = P := by
  cases P
  rfl

def seq (P Q : DeferredFrag Γ σ) : DeferredFrag Γ σ where
  Λ := P.Λ ⊕ Q.Λ
  finiteLabels := fun _ =>
    letI : Fintype P.Λ := P.finiteLabels ()
    letI : Fintype Q.Λ := Q.finiteLabels ()
    inferInstance
  entry := .inl P.entry
  m
    | .inl l => place Sum.inl (some (.inr Q.entry)) (P.m l)
    | .inr l => place Sum.inr none (Q.m l)

omit [DecidableEq K] in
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
  entry := ()
  m _ := place Empty.elim none q

omit [DecidableEq K] in
@[simp] theorem force_ofStmt (q : TM2.Stmt Γ Empty σ) :
    (ofStmt q).force = Frag.ofStmt q := rfl

def branch (q : TM2.Stmt Γ Bool σ) (P Q : DeferredFrag Γ σ) : DeferredFrag Γ σ where
  Λ := Unit ⊕ (P.Λ ⊕ Q.Λ)
  finiteLabels := fun _ =>
    letI : Fintype P.Λ := P.finiteLabels ()
    letI : Fintype Q.Λ := Q.finiteLabels ()
    inferInstance
  entry := .inl ()
  m
    | .inl _ => place (fun b : Bool => if b then .inr (.inl P.entry) else .inr (.inr Q.entry)) none q
    | .inr (.inl l) => place (fun l => .inr (.inl l)) none (P.m l)
    | .inr (.inr l) => place (fun l => .inr (.inr l)) none (Q.m l)

omit [DecidableEq K] in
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
  entry := .inl ()
  m
    | .inl _ => place (fun _ => .inr B.entry) none q
    | .inr l => place Sum.inr (some (.inl ())) (B.m l)

omit [DecidableEq K] in
@[simp] theorem force_loop (q : TM2.Stmt Γ Unit σ) (B : DeferredFrag Γ σ) :
    (loop q B).force = Frag.loop q B.force := by
  cases B
  unfold loop force Frag.loop
  apply frag_eq_same
  intro l
  cases l <;> rfl

/-- The transition function does not depend on the enumeration at all. -/
def step (P : DeferredFrag Γ σ) : TM2.Cfg Γ P.Λ σ → Option (TM2.Cfg Γ P.Λ σ) :=
  TM2.step P.m

theorem step_force (P : DeferredFrag Γ σ) :
    P.step = TM2.step P.force.m := rfl

end DeferredFrag
end Groundwork.TM
