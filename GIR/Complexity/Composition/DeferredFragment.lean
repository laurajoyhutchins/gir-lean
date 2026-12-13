import ToTuring.TM.Frag

/-! A staging representation for extraction. Finiteness data is delayed until
the caller actually needs the enumeration, while entry and transition code
remain executable. Each constructor forces to exactly the original Frag
constructor. No new machine semantics or proof assumptions. -/
namespace Groundwork.TM

open Turing

variable {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}

structure DeferredFrag (Γ : K → Type) (σ : Type) [DecidableEq K] where
  Λ : Type
  finiteLabels : Unit → Fintype Λ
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
  ⟨P.Λ, fun _ => P.fin, P.entry, P.m, fun l => TM2.stepAux (P.m l), fun _ _ _ => rfl⟩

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
