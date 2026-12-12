/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import GIR.Complexity.Composition.PolyTWitnessFold
import ToTuring.Lib.Bool
import ToTuring.EncLemmas

/-! Closure lemmas for `PolyTWitness`: if the arguments are computed in polynomial time, then so are
Boolean operations on them,
`decide` of propositions built from them with logical connectives, and equality tests (class `EqTWitness`).
The lemmas are data-valued, and each
is named after the function that it certifies. -/

namespace Groundwork.PolyTWitness

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

def and' {f g : α → Bool} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x && g x) := by
  exact (cond' hf hg (const false)).congr fun x => by cases f x <;> rfl

def or' {f g : α → Bool} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x || g x) := by
  exact (cond' hf (const true) hg).congr fun x => by cases f x <;> rfl

def not' {f : α → Bool} (hf : PolyTWitness f) :
    PolyTWitness (fun x => !f x) := by
  exact (cond' hf (const false) (const true)).congr fun x => by cases f x <;> rfl

def xor' {f g : α → Bool} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x ^^ g x) := by
  exact (cond' hf (not' hg) hg).congr fun x => by cases f x <;> cases g x <;> rfl

def toNat' {f : α → Bool} (hf : PolyTWitness f) :
    PolyTWitness (fun x => (f x).toNat) := by
  exact (cond' hf (const 1) (const 0)).congr fun x => by cases f x <;> rfl

def decide_eq_true {f : α → Bool} (hf : PolyTWitness f) :
    PolyTWitness (fun x => decide (f x = true)) := by
  exact hf.congr fun x => by cases f x <;> rfl

def decide_eq_false {f : α → Bool} (hf : PolyTWitness f) :
    PolyTWitness (fun x => decide (f x = false)) := by
  exact (not' hf).congr fun x => by cases f x <;> rfl

def decide_and {p q : α → Prop} [DecidablePred p] [DecidablePred q] (hp : PolyTWitness fun x => decide (p x))
    (hq : PolyTWitness fun x => decide (q x)) :
    PolyTWitness (fun x => decide (p x ∧ q x)) := by
  exact (and' hp hq).congr fun x => (Bool.decide_and _ _).symm

def decide_or {p q : α → Prop} [DecidablePred p] [DecidablePred q] (hp : PolyTWitness fun x => decide (p x))
    (hq : PolyTWitness fun x => decide (q x)) :
    PolyTWitness (fun x => decide (p x ∨ q x)) := by
  exact (or' hp hq).congr fun x => (Bool.decide_or _ _).symm

def decide_not {p : α → Prop} [DecidablePred p] (hp : PolyTWitness fun x => decide (p x)) :
    PolyTWitness (fun x => decide (¬ p x)) := by
  exact (not' hp).congr fun x => (_root_.decide_not (p := p x)).symm

/-- Equality on β can be tested in polynomial time. -/
class EqTWitness (β : Type) [Enc β] [DecidableEq β] where
  eq : PolyTWitness fun p : β × β => decide (p.1 = p.2)

def decide_eq [DecidableEq β] [EqTWitness β] {f g : α → β} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => decide (f x = g x)) := by
  exact comp EqTWitness.eq (prodMk hf hg)

def decide_ne [DecidableEq β] [EqTWitness β] {f g : α → β} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => decide (f x ≠ g x)) := by
  exact decide_not (decide_eq hf hg)

/-- `==` in polynomial time. The `BEq` instance is a separate argument, lawful but not necessarily
the one made from
`DecidableEq`: the instances of Lean's core library on pairs, options and lists are not. `EqTWitness` is
stated with `DecidableEq`. -/
def beq' [DecidableEq β] [EqTWitness β] [BEq β] [LawfulBEq β] {f g : α → β} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x == g x) := by
  exact (decide_eq hf hg).congr fun x => (beq_eq_decide _ _).symm

/-- `!=` in polynomial time (`BEq` as for `beq'`). -/
def bne' [DecidableEq β] [EqTWitness β] [BEq β] [LawfulBEq β] {f g : α → β} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x != g x) := by
  exact (not' (beq' hf hg)).congr fun _ => rfl

instance : EqTWitness Bool :=
  ⟨(not' (xor' (fst id') (snd id'))).congr fun p => by rcases p with ⟨_ | _, _ | _⟩ <;> rfl⟩
instance : EqTWitness Unit := ⟨(const true).congr fun _ => rfl⟩
instance [DecidableEq β] [DecidableEq γ] [EqTWitness β] [EqTWitness γ] : EqTWitness (β × γ) :=
  ⟨(and' (decide_eq (fst (fst id')) (fst (snd id'))) (decide_eq (snd (fst id')) (snd (snd id')))).congr fun p => by
    rw [← Bool.decide_and]; exact decide_eq_decide.2 Prod.ext_iff.symm⟩
instance [DecidableEq β] [EqTWitness β] : EqTWitness (Option β) :=
  ⟨(optionElim (o := fun p : Option β × Option β => p.1) (d := fun p => p.2.elim true fun _ => false)
      (f := fun p a => p.2.elim false fun b => decide (a = b)) (fst id')
      (optionElim (f := fun _ _ => false) (snd id') (const true) (const false))
      (optionElim (o := fun q : (Option β × Option β) × β => q.1.2) (f := fun q b => decide (q.2 = b)) (snd (fst id'))
        (const false) (decide_eq (snd (fst id')) (snd id')))).congr fun p => by
    rcases p with ⟨_ | a, _ | b⟩ <;> simp⟩
instance [DecidableEq β] [DecidableEq γ] [EqTWitness β] [EqTWitness γ] : EqTWitness (β ⊕ γ) :=
  ⟨(sumElim (s := fun p : (β ⊕ γ) × (β ⊕ γ) => p.1)
      (f := fun p a => p.2.elim (fun b => decide (a = b)) fun _ => false)
      (g := fun p a => p.2.elim (fun _ => false) fun b => decide (a = b)) (fst id')
      (sumElim (s := fun q : ((β ⊕ γ) × (β ⊕ γ)) × β => q.1.2) (f := fun q b => decide (q.2 = b)) (g := fun _ _ => false)
        (snd (fst id')) (decide_eq (snd (fst id')) (snd id')) (const false))
      (sumElim (s := fun q : ((β ⊕ γ) × (β ⊕ γ)) × γ => q.1.2) (f := fun _ _ => false) (g := fun q b => decide (q.2 = b))
        (snd (fst id')) (const false) (decide_eq (snd (fst id')) (snd id')))).congr fun p => by
    rcases p with ⟨a | a, b | b⟩ <;> simp⟩

end Groundwork.PolyTWitness
