/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Adapted from the existing PolyTWitness closure modules, retaining explicit
label intervals. No change to the encoded operation or polynomial contract.
-/
import GIR.Complexity.Composition.NumberedWitnessBool
import GIR.Complexity.Composition.PolyTWitnessList

namespace Groundwork.NumberedPolyTWitness


variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

def len_bound {f : α → β} (hf : NumberedPolyTWitness f) :
    PolyTWitness.LengthBound f := PolyTWitness.len_bound hf.witness

def len_bound_mem {f : α → β → γ} {l : α → List β}
    (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2)
    (hl : NumberedPolyTWitness l) : PolyTWitness.MemberLengthBound f l :=
  PolyTWitness.len_bound_mem hf.witness hl.witness

/-- A two-argument function after polynomial-time arguments. -/
def comp₂ {f : α → β → γ} {a : δ → α} {b : δ → β} (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2) (ha : NumberedPolyTWitness a)
    (hb : NumberedPolyTWitness b) : NumberedPolyTWitness fun x => f (a x) (b x) :=
  NumberedPolyTWitness.comp (f := fun p : α × β => f p.1 p.2) (g := fun x => (a x, b x)) hf (prodMk ha hb)

omit [Enc β] in
private theorem foldl_cons_eq (l acc : List β) : l.foldl (fun c e => e :: c) acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons e l ih => simp [ih]

/-- Pushing the members of one list, first to last, on another. -/
def reverseAppend {l l' : α → List β} (hl : NumberedPolyTWitness l) (hl' : NumberedPolyTWitness l') :
    NumberedPolyTWitness (fun x => (l x).reverse ++ l' x) := by
  obtain ⟨s, hs, _, hls⟩ := len_bound hl
  let h : NumberedPolyTWitness (fun x => (l x).foldl (fun c e => e :: c) (l' x)) := by
    refine foldl_add (g := fun _ c e => e :: c) hl hl' (cons' (snd (snd id')) (fst (snd id'))) (hs.add (PBWitness.const 2)) ?_
    intro x c e he
    have := (len_le_of_mem he).trans (hls x)
    simp only [len_cons]
    omega
  exact h.congr fun x => foldl_cons_eq _ _

def reverse {l : α → List β} (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).reverse) :=
  (reverseAppend hl (const [])).congr fun x => by simp

def append {l l' : α → List β} (hl : NumberedPolyTWitness l) (hl' : NumberedPolyTWitness l') :
    NumberedPolyTWitness (fun x => l x ++ l' x) :=
  (reverseAppend (reverse hl) hl').congr fun x => by simp

/-- The fold from the right when the fold of every suffix of the list has length at most t(len x). -/
def foldr {l : α → List ε} {a : α → γ} {g : α → ε → γ → γ} (hl : NumberedPolyTWitness l) (ha : NumberedPolyTWitness a)
    (hg : NumberedPolyTWitness fun p : α × ε × γ => g p.1 p.2.1 p.2.2)
    {t : Nat → Nat} (ht : PBWitness t)
    (hB : ∀ x (k : ℕ), len (((l x).drop k).foldr (g x) (a x)) ≤ t (len x)) :
    NumberedPolyTWitness (fun x => (l x).foldr (g x) (a x)) := by
  let hg' : NumberedPolyTWitness fun p : α × γ × ε => g p.1 p.2.2 p.2.1 :=
    NumberedPolyTWitness.comp (f := fun p : α × ε × γ => g p.1 p.2.1 p.2.2) (g := fun p : α × γ × ε => (p.1, p.2.2, p.2.1)) hg
      (prodMk (fst id') (prodMk (snd (snd id')) (fst (snd id'))))
  let h : NumberedPolyTWitness (fun x => (l x).reverse.foldl (fun c e => g x e c) (a x)) := by
    refine foldl (g := fun x c e => g x e c) (reverse hl) ha hg' ht (fun x k => ?_)
    rw [List.take_reverse, List.foldl_reverse]
    exact hB x _
  exact h.congr fun x => by rw [List.foldl_reverse]

/-- The fold from the right when every step adds at most b(len x) to the length. -/
def foldr_add {l : α → List ε} {a : α → γ} {g : α → ε → γ → γ} (hl : NumberedPolyTWitness l) (ha : NumberedPolyTWitness a)
    (hg : NumberedPolyTWitness fun p : α × ε × γ => g p.1 p.2.1 p.2.2)
    {b : Nat → Nat} (hb : PBWitness b)
    (hB : ∀ x c, ∀ e ∈ l x, len (g x e c) ≤ len c + b (len x)) :
    NumberedPolyTWitness (fun x => (l x).foldr (g x) (a x)) := by
  let hg' : NumberedPolyTWitness fun p : α × γ × ε => g p.1 p.2.2 p.2.1 :=
    NumberedPolyTWitness.comp (f := fun p : α × ε × γ => g p.1 p.2.1 p.2.2) (g := fun p : α × γ × ε => (p.1, p.2.2, p.2.1)) hg
      (prodMk (fst id') (prodMk (snd (snd id')) (fst (snd id'))))
  let h : NumberedPolyTWitness (fun x => (l x).reverse.foldl (fun c e => g x e c) (a x)) :=
    foldl_add (g := fun x c e => g x e c) (reverse hl) ha hg'
      hb (fun x c e he => hB x c e (List.mem_reverse.1 he))
  exact h.congr fun x => by rw [List.foldl_reverse]

def map {f : α → β → γ} {l : α → List β} (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2) (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).map (f x)) := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem hf hl
  let h : NumberedPolyTWitness (fun x => (l x).foldr (fun e c => f x e :: c) []) := by
    refine foldr_add (g := fun x e c => f x e :: c) hl (const [])
      (cons' (comp₂ hf (fst id') (fst (snd id'))) (snd (snd id'))) (hb.add (PBWitness.const 2)) ?_
    intro x c e he
    have := hfb x e he
    simp only [len_cons]
    omega
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih => simp [ih]

def filter {f : α → β → Bool} {l : α → List β} (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2) (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).filter (f x)) := by
  obtain ⟨s, hs, _, hls⟩ := len_bound hl
  let h : NumberedPolyTWitness (fun x => (l x).foldr (fun e c => bif f x e then e :: c else c) []) := by
    refine foldr_add (g := fun x e c => bif f x e then e :: c else c) hl (const [])
      (cond' (comp₂ hf (fst id') (fst (snd id'))) (cons' (fst (snd id')) (snd (snd id'))) (snd (snd id')))
      (hs.add (PBWitness.const 2)) ?_
    intro x c e he
    have := (len_le_of_mem he).trans (hls x)
    cases f x e
    · simp
    · simp only [Bool.cond_true, len_cons]
      omega
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih =>
      rw [List.foldr_cons, ih]
      cases hfe : f x e <;> simp [hfe]

def all {f : α → β → Bool} {l : α → List β} (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2) (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).all (f x)) := by
  let h : NumberedPolyTWitness (fun x => (l x).foldr (fun e c => f x e && c) true) := by
    refine foldr_add (g := fun x e c => f x e && c) hl (const true)
      (and' (comp₂ hf (fst id') (fst (snd id'))) (snd (snd id'))) (PBWitness.const 0) ?_
    intro x c e _
    simp [len_bool]
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih => simp [ih]

def any {f : α → β → Bool} {l : α → List β} (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2) (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).any (f x)) := by
  let h : NumberedPolyTWitness (fun x => (l x).foldr (fun e c => f x e || c) false) := by
    refine foldr_add (g := fun x e c => f x e || c) hl (const false)
      (or' (comp₂ hf (fst id') (fst (snd id'))) (snd (snd id'))) (PBWitness.const 0) ?_
    intro x c e _
    simp [len_bool]
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih => simp [ih]

def flatMap {f : α → β → List γ} {l : α → List β} (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2) (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).flatMap (f x)) := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem hf hl
  let h : NumberedPolyTWitness (fun x => (l x).foldr (fun e c => f x e ++ c) []) := by
    refine foldr_add (g := fun x e c => f x e ++ c) hl (const [])
      (append (comp₂ hf (fst id') (fst (snd id'))) (snd (snd id'))) hb ?_
    intro x c e he
    have := hfb x e he
    have := len_append (f x e) c
    omega
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih => simp [ih]

def filterMap {f : α → β → Option γ} {l : α → List β} (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2) (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).filterMap (f x)) := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem hf hl
  let h : NumberedPolyTWitness (fun x => (l x).foldr (fun e c => (f x e).elim c fun y => y :: c) []) := by
    refine foldr_add (g := fun x e c => (f x e).elim c fun y => y :: c) hl (const [])
      (optionElim (f := fun (p : α × β × List γ) y => y :: p.2.2) (comp₂ hf (fst id') (fst (snd id'))) (snd (snd id'))
        (cons' (snd id') (snd (snd (fst id'))))) hb ?_
    intro x c e he
    have := hfb x e he
    cases hfe : f x e with
    | none => simp
    | some y =>
      rw [hfe, len_some] at this
      simp only [Option.elim_some, len_cons]
      omega
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih => cases hfe : f x e <;> simp [ih, hfe]

def find? {f : α → β → Bool} {l : α → List β} (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2) (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).find? (f x)) := by
  obtain ⟨s, hs, _, hls⟩ := len_bound hl
  let h : NumberedPolyTWitness (fun x => (l x).foldr (fun e c => bif f x e then some e else c) none) := by
    refine foldr_add (g := fun x e c => bif f x e then some e else c) hl (const none)
      (cond' (comp₂ hf (fst id') (fst (snd id'))) (some' (fst (snd id'))) (snd (snd id')))
      (hs.add (PBWitness.const 4)) ?_
    intro x c e he
    have := (len_le_of_mem he).trans (hls x)
    cases f x e
    · simp
    · simp only [Bool.cond_true, len_some]
      omega
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih =>
      rw [List.foldr_cons, ih]
      cases hfe : f x e <;> simp [hfe]

end Groundwork.NumberedPolyTWitness
