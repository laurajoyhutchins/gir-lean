/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import GIR.Complexity.Composition.PolyTWitnessList
import ToTuring.Lib.List1b

/-! Polynomial time for lists: heads and tails, flatten, zip, options, and equality of lists.
Every lemma data-valued says that the operation it is named after preserves `PolyTWitness`. -/

namespace Groundwork.PolyTWitness

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

def flatten {l : α → List (List β)} (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).flatten) :=
  (flatMap (f := fun _ b => b) (snd id') hl).congr fun x => by simp

def isEmpty {l : α → List β} (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).isEmpty) :=
  (listCases (d := fun _ => true) (f := fun _ _ _ => false) hl (const true) (const false)).congr
    fun x => by cases l x <;> rfl

def head? {l : α → List β} (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).head?) :=
  (listCases (d := fun _ => none) (f := fun _ e _ => some e) hl (const none) (some' (fst (snd id')))).congr
    fun x => by cases l x <;> rfl

def headD {l : α → List β} {d : α → β} (hl : PolyTWitness l) (hd : PolyTWitness d) :
    PolyTWitness (fun x => (l x).headD (d x)) :=
  (listCases (d := d) (f := fun _ e _ => e) hl hd (fst (snd id'))).congr
    fun x => by cases l x <;> rfl

def tail {l : α → List β} (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).tail) :=
  (listCases (d := fun _ => []) (f := fun _ _ r => r) hl (const []) (snd (snd id'))).congr
    fun x => by cases l x <;> rfl

def getLast? {l : α → List β} (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).getLast?) :=
  (head? (reverse hl)).congr fun x => by simp

/-- One step of the zip: the state holds what is left of the second list and the pairs made so far,
last pair first. -/
/-- The step of the zip is polynomial-time. -/
def zipStep_poly : PolyTWitness fun p : (List γ × List (β × γ)) × β => PolyT.zipStep p.1 p.2 :=
  (listCases (l := fun p : (List γ × List (β × γ)) × β => p.1.1) (d := fun p => p.1)
    (f := fun p c r => (r, (p.2, c) :: p.1.2)) (fst (fst id')) (fst id')
    (prodMk (snd (snd id')) (cons' (prodMk (snd (fst id')) (fst (snd id'))) (snd (fst (fst id')))))).congr
    fun p => by rcases p with ⟨⟨_ | ⟨c, r⟩, acc⟩, e⟩ <;> rfl

/-- The zip is a fold of `PolyT.zipStep`, then a reversal. -/
def zip {l : α → List β} {l' : α → List γ} (hl : PolyTWitness l) (hl' : PolyTWitness l') :
    PolyTWitness (fun x => (l x).zip (l' x)) := by
  obtain ⟨_, t, ht, -, -, hlen⟩ := hl.elim
  let h : PolyTWitness fun x => (l x).foldl PolyT.zipStep (l' x, ([] : List (β × γ))) :=
    foldl_add (g := fun _ => PolyT.zipStep) hl (prodMk hl' (const []))
      (comp (g := fun p : α × (List γ × List (β × γ)) × β => (p.2.1, p.2.2)) zipStep_poly (snd id'))
      (ht.add (PBWitness.const 2)) (by
        rintro x ⟨_ | ⟨c, r⟩, acc⟩ e he
        · exact Nat.le_add_right _ _
        · have h1 := len_le_of_mem he
          have h2 := hlen x
          change len (r, (e, c) :: acc) ≤ len (c :: r, acc) + (t (len x) + 2)
          rw [len_pair, len_pair, len_cons, len_cons, len_pair]
          omega)
  exact (reverse (snd h)).congr fun x => by simp [PolyT.foldl_zipStep]

def optionMap {f : α → β → γ} {o : α → Option β} (hf : PolyTWitness fun p : α × β => f p.1 p.2) (ho : PolyTWitness o) :
    PolyTWitness (fun x => (o x).map (f x)) :=
  (optionElim (d := fun _ => none) (f := fun x b => some (f x b)) ho (const none) (some' hf)).congr
    fun x => by cases o x <;> rfl

def optionBind {f : α → β → Option γ} {o : α → Option β} (hf : PolyTWitness fun p : α × β => f p.1 p.2) (ho : PolyTWitness o) :
    PolyTWitness (fun x => (o x).bind (f x)) :=
  (optionElim (d := fun _ => none) (f := f) ho (const none) hf).congr
    fun x => by cases o x <;> rfl

def optionGetD {o : α → Option β} {d : α → β} (ho : PolyTWitness o) (hd : PolyTWitness d) :
    PolyTWitness (fun x => (o x).getD (d x)) :=
  (optionElim (d := d) (f := fun _ b => b) ho hd (snd id')).congr
    fun x => by cases o x <;> rfl

def optionIsSome {o : α → Option β} (ho : PolyTWitness o) :
    PolyTWitness (fun x => (o x).isSome) :=
  (optionElim (d := fun _ => false) (f := fun _ _ => true) ho (const false) (const true)).congr
    fun x => by cases o x <;> rfl

def optionIsNone {o : α → Option β} (ho : PolyTWitness o) :
    PolyTWitness (fun x => (o x).isNone) :=
  (optionElim (d := fun _ => true) (f := fun _ _ => false) ho (const true) (const false)).congr
    fun x => by cases o x <;> rfl

/-- One step of the comparison of two lists: the state holds "equal so far" and what is left of the
second list. -/
/-- The step of the comparison is polynomial-time. -/
def eqStep_poly [DecidableEq β] [EqTWitness β] : PolyTWitness fun p : (Bool × List β) × β => PolyT.eqStep p.1 p.2 :=
  (listCases (l := fun p : (Bool × List β) × β => p.1.2) (d := fun _ => (false, []))
    (f := fun p c r => (p.1.1 && decide (p.2 = c), r)) (snd (fst id')) (const (false, []))
    (prodMk (and' (fst (fst (fst id'))) (decide_eq (snd (fst id')) (fst (snd id')))) (snd (snd id')))).congr
    fun p => by rcases p with ⟨⟨b, _ | ⟨c, r⟩⟩, e⟩ <;> rfl

/-- Equality of lists is polynomial-time if equality of their elements is: a fold of `PolyT.eqStep`. -/
instance [DecidableEq β] [EqTWitness β] : EqTWitness (List β) := ⟨by
  have hb : ∀ b : Bool, len b = 1 := fun _ => rfl
  let h : PolyTWitness fun p : List β × List β => p.1.foldl PolyT.eqStep (true, p.2) :=
    foldl_add (g := fun _ => PolyT.eqStep) (fst id') (prodMk (const true) (snd id'))
      (comp (g := fun p : (List β × List β) × (Bool × List β) × β => (p.2.1, p.2.2)) eqStep_poly (snd id'))
      (PBWitness.const 0) (by
        rintro x ⟨b, _ | ⟨c, r⟩⟩ e -
        · change len (false, ([] : List β)) ≤ len (b, ([] : List β)) + 0
          rw [len_pair, len_pair, hb, hb]
        · change len (b && decide (e = c), r) ≤ len (b, c :: r) + 0
          rw [len_pair, len_pair, len_cons, hb, hb]
          omega)
  exact (and' (fst h) (isEmpty (snd h))).congr fun p => by simpa using PolyT.foldl_eqStep p.1 p.2 true⟩

end Groundwork.PolyTWitness
