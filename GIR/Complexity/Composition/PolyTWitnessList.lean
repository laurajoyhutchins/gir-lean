/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import GIR.Complexity.Composition.PolyTWitnessBool
import ToTuring.Lib.List1

/-! Polynomial time for lists: reverse, append, foldr, map, filter, all, any, flatMap, filterMap,
find?. Each lemma data-valued says that one function of `List` preserves `PolyTWitness`. Everything comes from the fold. -/

namespace Groundwork.PolyTWitness

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

structure LengthBound {α β : Type} [Enc α] [Enc β] (f : α → β) where
  bound : Nat → Nat
  polynomial : PBWitness bound
  monotone : Monotone bound
  lengthBound : ∀ x, len (f x) ≤ bound (len x)

structure MemberLengthBound {α β γ : Type} [Enc α] [Enc β] [Enc γ]
    (f : α → β → γ) (l : α → List β) where
  bound : Nat → Nat
  polynomial : PBWitness bound
  lengthBound : ∀ x, ∀ e ∈ l x, len (f x e) ≤ bound (len x)

/-- The length of the result of a polynomial-time function has a monotone polynomial bound. -/
def len_bound {f : α → β} (hf : PolyTWitness f) : LengthBound f := by
  exact ⟨hf.outputBound,hf.outputPolynomial,resourceMonomial_mono hf.outputParameters,hf.lengthSeparate⟩

/-- A function of the context and of a member of a polynomial-time list has values of polynomial
length. -/
def len_bound_mem {f : α → β → γ} {l : α → List β} (hf : PolyTWitness fun p : α × β => f p.1 p.2) (hl : PolyTWitness l) :
    MemberLengthBound f l := by
  obtain ⟨t, ht, hm, hft⟩ := len_bound hf
  obtain ⟨s, hs, _, hls⟩ := len_bound hl
  refine ⟨fun n => t (n + s n + 2), ht.comp ((PBWitness.id'.add hs).add (PBWitness.const 2)), fun x e he => ?_⟩
  refine (hft (x, e)).trans (hm ?_)
  rw [len_pair]
  have := (len_le_of_mem he).trans (hls x)
  omega

/-- A two-argument function after polynomial-time arguments. -/
def comp₂ {f : α → β → γ} {a : δ → α} {b : δ → β} (hf : PolyTWitness fun p : α × β => f p.1 p.2) (ha : PolyTWitness a)
    (hb : PolyTWitness b) : PolyTWitness fun x => f (a x) (b x) :=
  PolyTWitness.comp (f := fun p : α × β => f p.1 p.2) (g := fun x => (a x, b x)) hf (prodMk ha hb)

omit [Enc β] in
theorem foldl_cons_eq (l acc : List β) : l.foldl (fun c e => e :: c) acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons e l ih => simp [ih]

/-- Pushing the members of one list, first to last, on another. -/
def reverseAppend {l l' : α → List β} (hl : PolyTWitness l) (hl' : PolyTWitness l') :
    PolyTWitness (fun x => (l x).reverse ++ l' x) := by
  obtain ⟨s, hs, _, hls⟩ := len_bound hl
  let h : PolyTWitness (fun x => (l x).foldl (fun c e => e :: c) (l' x)) := by
    refine foldl_add (g := fun _ c e => e :: c) hl hl' (cons' (snd (snd id')) (fst (snd id'))) (hs.add (PBWitness.const 2)) ?_
    intro x c e he
    have := (len_le_of_mem he).trans (hls x)
    simp only [len_cons]
    omega
  exact h.congr fun x => foldl_cons_eq _ _

def reverse {l : α → List β} (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).reverse) :=
  (reverseAppend hl (const [])).congr fun x => by simp

def append {l l' : α → List β} (hl : PolyTWitness l) (hl' : PolyTWitness l') :
    PolyTWitness (fun x => l x ++ l' x) :=
  (reverseAppend (reverse hl) hl').congr fun x => by simp

/-- The fold from the right when the fold of every suffix of the list has length at most t(len x). -/
def foldr {l : α → List ε} {a : α → γ} {g : α → ε → γ → γ} (hl : PolyTWitness l) (ha : PolyTWitness a)
    (hg : PolyTWitness fun p : α × ε × γ => g p.1 p.2.1 p.2.2)
    {t : Nat → Nat} (ht : PBWitness t)
    (hB : ∀ x (k : ℕ), len (((l x).drop k).foldr (g x) (a x)) ≤ t (len x)) :
    PolyTWitness (fun x => (l x).foldr (g x) (a x)) := by
  let hg' : PolyTWitness fun p : α × γ × ε => g p.1 p.2.2 p.2.1 :=
    PolyTWitness.comp (f := fun p : α × ε × γ => g p.1 p.2.1 p.2.2) (g := fun p : α × γ × ε => (p.1, p.2.2, p.2.1)) hg
      (prodMk (fst id') (prodMk (snd (snd id')) (fst (snd id'))))
  let h : PolyTWitness (fun x => (l x).reverse.foldl (fun c e => g x e c) (a x)) := by
    refine foldl (g := fun x c e => g x e c) (reverse hl) ha hg' ht (fun x k => ?_)
    rw [List.take_reverse, List.foldl_reverse]
    exact hB x _
  exact h.congr fun x => by rw [List.foldl_reverse]

/-- The fold from the right when every step adds at most b(len x) to the length. -/
def foldr_add {l : α → List ε} {a : α → γ} {g : α → ε → γ → γ} (hl : PolyTWitness l) (ha : PolyTWitness a)
    (hg : PolyTWitness fun p : α × ε × γ => g p.1 p.2.1 p.2.2)
    {b : Nat → Nat} (hb : PBWitness b)
    (hB : ∀ x c, ∀ e ∈ l x, len (g x e c) ≤ len c + b (len x)) :
    PolyTWitness (fun x => (l x).foldr (g x) (a x)) := by
  let hg' : PolyTWitness fun p : α × γ × ε => g p.1 p.2.2 p.2.1 :=
    PolyTWitness.comp (f := fun p : α × ε × γ => g p.1 p.2.1 p.2.2) (g := fun p : α × γ × ε => (p.1, p.2.2, p.2.1)) hg
      (prodMk (fst id') (prodMk (snd (snd id')) (fst (snd id'))))
  let h : PolyTWitness (fun x => (l x).reverse.foldl (fun c e => g x e c) (a x)) :=
    foldl_add (g := fun x c e => g x e c) (reverse hl) ha hg'
      hb (fun x c e he => hB x c e (List.mem_reverse.1 he))
  exact h.congr fun x => by rw [List.foldl_reverse]

end Groundwork.PolyTWitness

namespace Groundwork

/-- Typed constructors needed by the shared list-closure recipes. Each
interpretation supplies its existing machine and resource certificates. -/
structure ListWitnessAlgebra (W : {α β : Type} → [Enc α] → [Enc β] → (α → β) → Type) where
  id' : ∀ {α : Type} [Enc α], W (fun x : α => x)
  const : ∀ {α β : Type} [Enc α] [Enc β], (b : β) → W (fun _ : α => b)
  fst : ∀ {α β γ : Type} [Enc α] [Enc β] [Enc γ] {f : α → β × γ},
    W f → W (fun x => (f x).1)
  snd : ∀ {α β γ : Type} [Enc α] [Enc β] [Enc γ] {f : α → β × γ},
    W f → W (fun x => (f x).2)
  comp₂ : ∀ {α β γ δ : Type} [Enc α] [Enc β] [Enc γ] [Enc δ]
    {f : α → β → γ} {a : δ → α} {b : δ → β},
    W (fun p : α × β => f p.1 p.2) → W a → W b → W (fun x => f (a x) (b x))
  congr : ∀ {α β : Type} [Enc α] [Enc β] {f g : α → β},
    W f → (∀ x, f x = g x) → W g
  cons' : ∀ {α β : Type} [Enc α] [Enc β] {f : α → β} {l : α → List β},
    W f → W l → W (fun x => f x :: l x)
  cond' : ∀ {α β : Type} [Enc α] [Enc β] {c : α → Bool} {f g : α → β},
    W c → W f → W g → W (fun x => bif c x then f x else g x)
  and' : ∀ {α : Type} [Enc α] {f g : α → Bool},
    W f → W g → W (fun x => f x && g x)
  or' : ∀ {α : Type} [Enc α] {f g : α → Bool},
    W f → W g → W (fun x => f x || g x)
  some' : ∀ {α β : Type} [Enc α] [Enc β] {f : α → β},
    W f → W (fun x => some (f x))
  append : ∀ {α β : Type} [Enc α] [Enc β] {l l' : α → List β},
    W l → W l' → W (fun x => l x ++ l' x)
  optionElim : ∀ {α β γ : Type} [Enc α] [Enc β] [Enc γ]
    {o : α → Option β} {d : α → γ} {f : α → β → γ},
    W o → W d → W (fun p : α × β => f p.1 p.2) → W (fun x => (o x).elim (d x) (f x))
  len_bound : ∀ {α β : Type} [Enc α] [Enc β] {f : α → β},
    W f → PolyTWitness.LengthBound f
  len_bound_mem : ∀ {α β γ : Type} [Enc α] [Enc β] [Enc γ]
    {f : α → β → γ} {l : α → List β},
    W (fun p : α × β => f p.1 p.2) → W l → PolyTWitness.MemberLengthBound f l
  foldr_add : ∀ {α γ ε : Type} [Enc α] [Enc γ] [Enc ε]
    {l : α → List ε} {a : α → γ} {g : α → ε → γ → γ},
    W l → W a → W (fun p : α × ε × γ => g p.1 p.2.1 p.2.2) →
    ∀ {b : Nat → Nat}, PBWitness b →
    (∀ x c, ∀ e ∈ l x, len (g x e c) ≤ len c + b (len x)) →
    W (fun x => (l x).foldr (g x) (a x))

namespace ListWitnessAlgebra

variable {W : {α β : Type} → [Enc α] → [Enc β] → (α → β) → Type}
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

def map (ops : ListWitnessAlgebra W) {f : α → β → γ} {l : α → List β} (hf : W fun p : α × β => f p.1 p.2) (hl : W l) :
    W (fun x => (l x).map (f x)) := by
  obtain ⟨b, hb, hfb⟩ := ops.len_bound_mem hf hl
  let h : W (fun x => (l x).foldr (fun e c => f x e :: c) []) := by
    refine ops.foldr_add (g := fun x e c => f x e :: c) hl (ops.const [])
      (ops.cons' (ops.comp₂ hf (ops.fst ops.id') (ops.fst (ops.snd ops.id'))) (ops.snd (ops.snd ops.id'))) (hb.add (PBWitness.const 2)) ?_
    intro x c e he
    have := hfb x e he
    simp only [len_cons]
    omega
  exact ops.congr h fun x => by induction l x with
    | nil => rfl
    | cons e r ih => simp [ih]

def filter (ops : ListWitnessAlgebra W) {f : α → β → Bool} {l : α → List β} (hf : W fun p : α × β => f p.1 p.2) (hl : W l) :
    W (fun x => (l x).filter (f x)) := by
  obtain ⟨s, hs, _, hls⟩ := ops.len_bound hl
  let h : W (fun x => (l x).foldr (fun e c => bif f x e then e :: c else c) []) := by
    refine ops.foldr_add (g := fun x e c => bif f x e then e :: c else c) hl (ops.const [])
      (ops.cond' (ops.comp₂ hf (ops.fst ops.id') (ops.fst (ops.snd ops.id'))) (ops.cons' (ops.fst (ops.snd ops.id')) (ops.snd (ops.snd ops.id'))) (ops.snd (ops.snd ops.id')))
      (hs.add (PBWitness.const 2)) ?_
    intro x c e he
    have := (len_le_of_mem he).trans (hls x)
    cases f x e
    · simp
    · simp only [Bool.cond_true, len_cons]
      omega
  exact ops.congr h fun x => by induction l x with
    | nil => rfl
    | cons e r ih =>
      rw [List.foldr_cons, ih]
      cases hfe : f x e <;> simp [hfe]

def all (ops : ListWitnessAlgebra W) {f : α → β → Bool} {l : α → List β} (hf : W fun p : α × β => f p.1 p.2) (hl : W l) :
    W (fun x => (l x).all (f x)) := by
  let h : W (fun x => (l x).foldr (fun e c => f x e && c) true) := by
    refine ops.foldr_add (g := fun x e c => f x e && c) hl (ops.const true)
      (ops.and' (ops.comp₂ hf (ops.fst ops.id') (ops.fst (ops.snd ops.id'))) (ops.snd (ops.snd ops.id'))) (PBWitness.const 0) ?_
    intro x c e _
    simp [len_bool]
  exact ops.congr h fun x => by induction l x with
    | nil => rfl
    | cons e r ih => simp [ih]

def any (ops : ListWitnessAlgebra W) {f : α → β → Bool} {l : α → List β} (hf : W fun p : α × β => f p.1 p.2) (hl : W l) :
    W (fun x => (l x).any (f x)) := by
  let h : W (fun x => (l x).foldr (fun e c => f x e || c) false) := by
    refine ops.foldr_add (g := fun x e c => f x e || c) hl (ops.const false)
      (ops.or' (ops.comp₂ hf (ops.fst ops.id') (ops.fst (ops.snd ops.id'))) (ops.snd (ops.snd ops.id'))) (PBWitness.const 0) ?_
    intro x c e _
    simp [len_bool]
  exact ops.congr h fun x => by induction l x with
    | nil => rfl
    | cons e r ih => simp [ih]

def flatMap (ops : ListWitnessAlgebra W) {f : α → β → List γ} {l : α → List β} (hf : W fun p : α × β => f p.1 p.2) (hl : W l) :
    W (fun x => (l x).flatMap (f x)) := by
  obtain ⟨b, hb, hfb⟩ := ops.len_bound_mem hf hl
  let h : W (fun x => (l x).foldr (fun e c => f x e ++ c) []) := by
    refine ops.foldr_add (g := fun x e c => f x e ++ c) hl (ops.const [])
      (ops.append (ops.comp₂ hf (ops.fst ops.id') (ops.fst (ops.snd ops.id'))) (ops.snd (ops.snd ops.id'))) hb ?_
    intro x c e he
    have := hfb x e he
    have := len_append (f x e) c
    omega
  exact ops.congr h fun x => by induction l x with
    | nil => rfl
    | cons e r ih => simp [ih]

def filterMap (ops : ListWitnessAlgebra W) {f : α → β → Option γ} {l : α → List β} (hf : W fun p : α × β => f p.1 p.2) (hl : W l) :
    W (fun x => (l x).filterMap (f x)) := by
  obtain ⟨b, hb, hfb⟩ := ops.len_bound_mem hf hl
  let h : W (fun x => (l x).foldr (fun e c => (f x e).elim c fun y => y :: c) []) := by
    refine ops.foldr_add (g := fun x e c => (f x e).elim c fun y => y :: c) hl (ops.const [])
      (ops.optionElim (f := fun (p : α × β × List γ) y => y :: p.2.2) (ops.comp₂ hf (ops.fst ops.id') (ops.fst (ops.snd ops.id'))) (ops.snd (ops.snd ops.id'))
        (ops.cons' (ops.snd ops.id') (ops.snd (ops.snd (ops.fst ops.id'))))) hb ?_
    intro x c e he
    have := hfb x e he
    cases hfe : f x e with
    | none => simp
    | some y =>
      rw [hfe, len_some] at this
      simp only [Option.elim_some, len_cons]
      omega
  exact ops.congr h fun x => by induction l x with
    | nil => rfl
    | cons e r ih => cases hfe : f x e <;> simp [ih, hfe]

def find? (ops : ListWitnessAlgebra W) {f : α → β → Bool} {l : α → List β} (hf : W fun p : α × β => f p.1 p.2) (hl : W l) :
    W (fun x => (l x).find? (f x)) := by
  obtain ⟨s, hs, _, hls⟩ := ops.len_bound hl
  let h : W (fun x => (l x).foldr (fun e c => bif f x e then some e else c) none) := by
    refine ops.foldr_add (g := fun x e c => bif f x e then some e else c) hl (ops.const none)
      (ops.cond' (ops.comp₂ hf (ops.fst ops.id') (ops.fst (ops.snd ops.id'))) (ops.some' (ops.fst (ops.snd ops.id'))) (ops.snd (ops.snd ops.id')))
      (hs.add (PBWitness.const 4)) ?_
    intro x c e he
    have := (len_le_of_mem he).trans (hls x)
    cases f x e
    · simp
    · simp only [Bool.cond_true, len_some]
      omega
  exact ops.congr h fun x => by induction l x with
    | nil => rfl
    | cons e r ih =>
      rw [List.foldr_cons, ih]
      cases hfe : f x e <;> simp [hfe]

end ListWitnessAlgebra
end Groundwork

namespace Groundwork.PolyTWitness

variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

/-- Interpret the shared list-closure recipes using the existing primitives. -/
def listWitnessAlgebra : ListWitnessAlgebra @PolyTWitness where
  id' := @PolyTWitness.id'
  const := @PolyTWitness.const
  fst := @PolyTWitness.fst
  snd := @PolyTWitness.snd
  comp₂ := @PolyTWitness.comp₂
  congr := @PolyTWitness.congr
  cons' := @PolyTWitness.cons'
  cond' := @PolyTWitness.cond'
  and' := @PolyTWitness.and'
  or' := @PolyTWitness.or'
  some' := @PolyTWitness.some'
  append := @PolyTWitness.append
  optionElim := @PolyTWitness.optionElim
  len_bound := @PolyTWitness.len_bound
  len_bound_mem := @PolyTWitness.len_bound_mem
  foldr_add := @PolyTWitness.foldr_add

def map {f : α → β → γ} {l : α → List β} (hf : PolyTWitness fun p : α × β => f p.1 p.2) (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).map (f x)) :=
  ListWitnessAlgebra.map listWitnessAlgebra hf hl

def filter {f : α → β → Bool} {l : α → List β} (hf : PolyTWitness fun p : α × β => f p.1 p.2) (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).filter (f x)) :=
  ListWitnessAlgebra.filter listWitnessAlgebra hf hl

def all {f : α → β → Bool} {l : α → List β} (hf : PolyTWitness fun p : α × β => f p.1 p.2) (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).all (f x)) :=
  ListWitnessAlgebra.all listWitnessAlgebra hf hl

def any {f : α → β → Bool} {l : α → List β} (hf : PolyTWitness fun p : α × β => f p.1 p.2) (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).any (f x)) :=
  ListWitnessAlgebra.any listWitnessAlgebra hf hl

def flatMap {f : α → β → List γ} {l : α → List β} (hf : PolyTWitness fun p : α × β => f p.1 p.2) (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).flatMap (f x)) :=
  ListWitnessAlgebra.flatMap listWitnessAlgebra hf hl

def filterMap {f : α → β → Option γ} {l : α → List β} (hf : PolyTWitness fun p : α × β => f p.1 p.2) (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).filterMap (f x)) :=
  ListWitnessAlgebra.filterMap listWitnessAlgebra hf hl

def find? {f : α → β → Bool} {l : α → List β} (hf : PolyTWitness fun p : α × β => f p.1 p.2) (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).find? (f x)) :=
  ListWitnessAlgebra.find? listWitnessAlgebra hf hl

end Groundwork.PolyTWitness
