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
  labelCode : Unit → LabelCode Λ
  entry : Λ
  m : Λ → TM2.Stmt Γ Λ σ
  /-- Fused execution of one placed statement, without rebuilding its syntax. -/
  execute : Λ → σ → (∀ k, List (Γ k)) → TM2.Cfg Γ Λ σ
  /-- Exact agreement with the original statement interpreter. -/
  execute_eq : ∀ l v S, execute l v S = TM2.stepAux (m l) v S

namespace DeferredFrag

def force (P : DeferredFrag Γ σ) : Frag Γ σ where
  Λ := P.Λ
  code := P.labelCode ()
  entry := P.entry
  m := P.m

def ofFrag (P : Frag Γ σ) : DeferredFrag Γ σ :=
  ⟨P.Λ, fun _ => P.code, P.entry, P.m, fun l => TM2.stepAux (P.m l), fun _ _ _ => rfl⟩

@[simp] theorem force_ofFrag (P : Frag Γ σ) : (ofFrag P).force = P := by
  cases P
  rfl

def seq (P Q : DeferredFrag Γ σ) : DeferredFrag Γ σ where
  Λ := P.Λ ⊕ Q.Λ
  labelCode := fun _ => LabelCode.sum (P.labelCode ()) (Q.labelCode ())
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
    (P.seq Q).force = P.force.seq Q.force := rfl

def ofStmt (q : TM2.Stmt Γ Empty σ) : DeferredFrag Γ σ where
  Λ := Unit
  labelCode := fun _ => LabelCode.unit
  entry := ()
  m _ := place Empty.elim none q
  execute _ v S := placeCfg Empty.elim none (TM2.stepAux q v S)
  execute_eq := by intro l v S; rw [stepAux_place]

@[simp] theorem force_ofStmt (q : TM2.Stmt Γ Empty σ) :
    (ofStmt q).force = Frag.ofStmt q := rfl

def branch (q : TM2.Stmt Γ Bool σ) (P Q : DeferredFrag Γ σ) : DeferredFrag Γ σ where
  Λ := Unit ⊕ (P.Λ ⊕ Q.Λ)
  labelCode := fun _ => LabelCode.sum LabelCode.unit (LabelCode.sum (P.labelCode ()) (Q.labelCode ()))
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
    (branch q P Q).force = Frag.branch q P.force Q.force := rfl

def loop (q : TM2.Stmt Γ Unit σ) (B : DeferredFrag Γ σ) : DeferredFrag Γ σ where
  Λ := Unit ⊕ B.Λ
  labelCode := fun _ => LabelCode.sum LabelCode.unit (B.labelCode ())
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
    (loop q B).force = Frag.loop q B.force := rfl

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
