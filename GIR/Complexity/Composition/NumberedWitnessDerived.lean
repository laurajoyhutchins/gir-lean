/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Derived from the existing ToTuring list and unary closures.
-/
import GIR.Complexity.Composition.NumberedWitnessListIndex
import Lean.Elab.Tactic.SolveByElim

namespace Groundwork.NumberedPolyTWitness
variable {α β γ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc ε]

def take {n : α → Nat} {l : α → List β} (hn : NumberedPolyTWitness n)
    (hl : NumberedPolyTWitness l) : NumberedPolyTWitness (fun x => (l x).take (n x)) :=
  (reverse (drop (sub (length hl) hn) (reverse hl))).congr fun x => by
    have := List.take_reverse (xs := (l x).reverse) (i := n x)
    simpa using this.symm

def getD {n : α → Nat} {l : α → List β} {d : α → β}
    (hl : NumberedPolyTWitness l) (hn : NumberedPolyTWitness n) (hd : NumberedPolyTWitness d) :
    NumberedPolyTWitness (fun x => (l x).getD (n x) (d x)) :=
  (optionGetD (getElem? hl hn) hd).congr fun _ => List.getD_eq_getElem?_getD.symm

def boolIte {c : α → Bool} {f g : α → β}
    (hc : NumberedPolyTWitness c) (hf : NumberedPolyTWitness f) (hg : NumberedPolyTWitness g) :
    NumberedPolyTWitness (fun x => if c x then f x else g x) :=
  (cond' hc hf hg).congr fun x => by cases c x <;> rfl

def product {l : α → List β} {r : α → List γ}
    (hl : NumberedPolyTWitness l) (hr : NumberedPolyTWitness r) :
    NumberedPolyTWitness (fun x => (l x).product (r x)) :=
  let inner : NumberedPolyTWitness (fun p : α × β => (r p.1).map (fun c => (p.2,c))) :=
    map (f := fun (p : α × β) (c : γ) => (p.2,c))
      (prodMk (snd (fst id')) (snd id')) (comp hr (fst id'))
  (flatMap (f := fun x b => (r x).map (fun c => (b,c))) inner hl).congr fun _ => rfl

def range {f : α → Nat} (hf : UnaryWitness f) :
    NumberedPolyTWitness (fun x => List.range (f x)) :=
  (rangeLength hf).congr fun x => by rw [List.length_replicate]

def unary_of_length {l : α → List β} (hl : NumberedPolyTWitness l) :
    UnaryWitness (fun x => (l x).length) :=
  (map (const ()) hl).congr fun x => List.map_const'

def unary_const (n : Nat) : UnaryWitness (fun _ : α => n) := const _

def unary_comp {A B : Type} [Enc A] [Enc B] {f : A → Nat} {g : B → A}
    (hf : UnaryWitness f) (hg : NumberedPolyTWitness g) : UnaryWitness (fun x => f (g x)) := comp hf hg

def unary_poly {f : α → Nat} (hf : UnaryWitness f) : NumberedPolyTWitness f :=
  (length hf).congr fun _ => List.length_replicate

def unary_add {f g : α → Nat} (hf : UnaryWitness f) (hg : UnaryWitness g) :
    UnaryWitness (fun x => f x+g x) :=
  (append hf hg).congr fun _ => List.replicate_append_replicate

def unary_mul {f g : α → Nat} (hf : UnaryWitness f) (hg : UnaryWitness g) :
    UnaryWitness (fun x => f x*g x) :=
  (flatMap (comp hg (fst id')) hf).congr fun x => by
    rw [List.flatMap_replicate,List.flatten_replicate_replicate]

def unary_of_le {f g : α → Nat} (hg : UnaryWitness g)
    (hf : NumberedPolyTWitness f) (h : ∀ c, f c ≤ g c) : UnaryWitness f :=
  (take hf hg).congr fun x => by rw [List.take_replicate,Nat.min_eq_left (h x)]

/-- A polynomial bound with its proof and numerical witness retained in Type.
The adapters allow a literal port of the original bounded-fold certificates. -/
structure Bound (P : (Nat → Nat) → Prop) where
  bound : Nat → Nat
  poly : PBWitness bound
  valid : P bound

def foldlBound {l : α → List ε} {a : α → γ} {g : α → γ → ε → γ}
    (hl : NumberedPolyTWitness l) (ha : NumberedPolyTWitness a)
    (hg : NumberedPolyTWitness fun p : α × γ × ε => g p.1 p.2.1 p.2.2)
    (b : Bound (fun t => ∀ x k, len (((l x).take k).foldl (g x) (a x)) ≤ t (len x))) :
    NumberedPolyTWitness (fun x => (l x).foldl (g x) (a x)) :=
  foldl hl ha hg b.poly b.valid

def foldlAddBound {l : α → List ε} {a : α → γ} {g : α → γ → ε → γ}
    (hl : NumberedPolyTWitness l) (ha : NumberedPolyTWitness a)
    (hg : NumberedPolyTWitness fun p : α × γ × ε => g p.1 p.2.1 p.2.2)
    (b : Bound (fun t => ∀ x c, ∀ e ∈ l x, len (g x c e) ≤ len c + t (len x))) :
    NumberedPolyTWitness (fun x => (l x).foldl (g x) (a x)) :=
  foldl_add hl ha hg b.poly b.valid

def foldrBound {l : α → List ε} {a : α → γ} {g : α → ε → γ → γ}
    (hl : NumberedPolyTWitness l) (ha : NumberedPolyTWitness a)
    (hg : NumberedPolyTWitness fun p : α × ε × γ => g p.1 p.2.1 p.2.2)
    (b : Bound (fun t => ∀ x k, len (((l x).drop k).foldr (g x) (a x)) ≤ t (len x))) :
    NumberedPolyTWitness (fun x => (l x).foldr (g x) (a x)) :=
  foldr hl ha hg b.poly b.valid

def foldrAddBound {l : α → List ε} {a : α → γ} {g : α → ε → γ → γ}
    (hl : NumberedPolyTWitness l) (ha : NumberedPolyTWitness a)
    (hg : NumberedPolyTWitness fun p : α × ε × γ => g p.1 p.2.1 p.2.2)
    (b : Bound (fun t => ∀ x c, ∀ e ∈ l x, len (g x e c) ≤ len c + t (len x))) :
    NumberedPolyTWitness (fun x => (l x).foldr (g x) (a x)) :=
  foldr_add hl ha hg b.poly b.valid

private def seenStep [BEq β] (acc : List β) (e : β) : List β :=
  if acc.any (fun a => e == a) then acc else e :: acc

private theorem eraseDups_fold [BEq β] (xs : List β) (acc : List β) :
    List.eraseDupsBy.loop (· == ·) xs acc = (xs.foldl seenStep acc).reverse := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.eraseDupsBy.loop,List.foldl_cons,seenStep]
    cases h : acc.any (fun e => a == e) <;> simp_all

def eraseDups [BEq β] [LawfulBEq β] [DecidableEq β] [NumberedEqT β]
    {l : α → List β} (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).eraseDups) := by
  let step : NumberedPolyTWitness (fun p : List β × β => seenStep p.1 p.2) :=
    boolIte (any (f := fun p a => p.2 == a) (beq' (snd (fst id')) (snd id')) (fst id'))
      (fst id') (cons' (snd id') (fst id'))
  let h : NumberedPolyTWitness (fun x => (l x).foldl seenStep []) :=
    foldl_add (g := fun _ => seenStep) hl (const []) (comp step (snd id'))
      ((len_bound hl).polynomial.add (PBWitness.const 2)) (by
        intro x a e he
        have h := (len_le_of_mem he).trans ((len_bound hl).lengthBound x)
        unfold seenStep
        split
        · omega
        · rw [len_cons]; omega)
  exact (reverse h).congr fun x => (eraseDups_fold (l x) []).symm

end Groundwork.NumberedPolyTWitness

/-- Elaboration-time composition of data-valued rules, never choice from a
propositional certificate. Restrict the search to named executable closures;
complex compositions and growth bounds are still supplied explicitly. -/
macro "numbered_fun" : tactic => `(tactic|
  solve_by_elim (maxDepth := 24) only [*,
    Groundwork.NumberedPolyTWitness.id', Groundwork.NumberedPolyTWitness.const,
    Groundwork.NumberedPolyTWitness.prodMk, Groundwork.NumberedPolyTWitness.fst,
    Groundwork.NumberedPolyTWitness.snd, Groundwork.NumberedPolyTWitness.some',
    Groundwork.NumberedPolyTWitness.inl', Groundwork.NumberedPolyTWitness.inr',
    Groundwork.NumberedPolyTWitness.cons', Groundwork.NumberedPolyTWitness.ite',
    Groundwork.NumberedPolyTWitness.boolIte, Groundwork.NumberedPolyTWitness.cond',
    Groundwork.NumberedPolyTWitness.and', Groundwork.NumberedPolyTWitness.or',
    Groundwork.NumberedPolyTWitness.not', Groundwork.NumberedPolyTWitness.xor',
    Groundwork.NumberedPolyTWitness.decide_eq, Groundwork.NumberedPolyTWitness.decide_ne,
    Groundwork.NumberedPolyTWitness.decide_le, Groundwork.NumberedPolyTWitness.decide_lt,
    Groundwork.NumberedPolyTWitness.decide_and, Groundwork.NumberedPolyTWitness.decide_or,
    Groundwork.NumberedPolyTWitness.decide_not, Groundwork.NumberedPolyTWitness.beq',
    Groundwork.NumberedPolyTWitness.bne', Groundwork.NumberedPolyTWitness.add,
    Groundwork.NumberedPolyTWitness.sub, Groundwork.NumberedPolyTWitness.mul,
    Groundwork.NumberedPolyTWitness.div, Groundwork.NumberedPolyTWitness.mod,
    Groundwork.NumberedPolyTWitness.min', Groundwork.NumberedPolyTWitness.max',
    Groundwork.NumberedPolyTWitness.bits, Groundwork.NumberedPolyTWitness.log2',
    Groundwork.NumberedPolyTWitness.size', Groundwork.NumberedPolyTWitness.natCast,
    Groundwork.NumberedPolyTWitness.toNat, Groundwork.NumberedPolyTWitness.negZ,
    Groundwork.NumberedPolyTWitness.addZ, Groundwork.NumberedPolyTWitness.subZ,
    Groundwork.NumberedPolyTWitness.mulZ, Groundwork.NumberedPolyTWitness.natAbs,
    Groundwork.NumberedPolyTWitness.decide_leZ, Groundwork.NumberedPolyTWitness.decide_ltZ,
    Groundwork.NumberedPolyTWitness.length, Groundwork.NumberedPolyTWitness.sum,
    Groundwork.NumberedPolyTWitness.headD, Groundwork.NumberedPolyTWitness.head?,
    Groundwork.NumberedPolyTWitness.tail, Groundwork.NumberedPolyTWitness.isEmpty,
    Groundwork.NumberedPolyTWitness.reverse, Groundwork.NumberedPolyTWitness.append,
    Groundwork.NumberedPolyTWitness.zip, Groundwork.NumberedPolyTWitness.zipIdx,
    Groundwork.NumberedPolyTWitness.flatten, Groundwork.NumberedPolyTWitness.take,
    Groundwork.NumberedPolyTWitness.drop, Groundwork.NumberedPolyTWitness.getD,
    Groundwork.NumberedPolyTWitness.getElem?, Groundwork.NumberedPolyTWitness.optionGetD,
    Groundwork.NumberedPolyTWitness.optionIsSome, Groundwork.NumberedPolyTWitness.optionIsNone,
    Groundwork.NumberedPolyTWitness.optionMap, Groundwork.NumberedPolyTWitness.optionBind,
    Groundwork.NumberedPolyTWitness.map, Groundwork.NumberedPolyTWitness.flatMap,
    Groundwork.NumberedPolyTWitness.filter, Groundwork.NumberedPolyTWitness.filterMap,
    Groundwork.NumberedPolyTWitness.any, Groundwork.NumberedPolyTWitness.all,
    Groundwork.NumberedPolyTWitness.contains, Groundwork.NumberedPolyTWitness.count,
    Groundwork.NumberedPolyTWitness.countP, Groundwork.NumberedPolyTWitness.idxOf,
    Groundwork.NumberedPolyTWitness.find?, Groundwork.NumberedPolyTWitness.product,
    Groundwork.NumberedPolyTWitness.takeWhile, Groundwork.NumberedPolyTWitness.eraseDups])
