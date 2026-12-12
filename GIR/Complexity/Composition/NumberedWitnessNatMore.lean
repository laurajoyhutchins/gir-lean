/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Adapted from ToTuring/Lib/Nat1b.lean and List2/3.lean.
-/
import GIR.Complexity.Composition.NumberedWitnessNat
import ToTuring.Lib.List3

namespace Groundwork.NumberedPolyTWitness
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

private theorem size_succ_le (c : Nat) : Nat.size (c + 1) ≤ Nat.size c + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self c
  omega

private theorem foldl_succ_eq {β : Type} (l : List β) (n : Nat) :
    l.foldl (fun c _ => c + 1) n = n + l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons e r ih => rw [List.foldl_cons, ih, List.length_cons]; omega

def length {l : α → List β} (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).length) := by
  let h : NumberedPolyTWitness (fun x => (l x).foldl (fun c _ => c+1) 0) := by
    refine foldl_add (g := fun _ c _ => c+1) hl (const 0)
      (add (fst (snd id')) (const 1)) (PBWitness.const 3) ?_
    intro x c e _
    have := size_succ_le c
    rw [len_nat,len_nat]
    omega
  exact h.congr fun x => by rw [foldl_succ_eq,Nat.zero_add]

private theorem foldl_drop {ε β : Type} (m : List ε) (n : ℕ) (l : List β) :
    m.foldl (fun (s : ℕ × List β) (_ : ε) => (s.1 - 1, if s.1 = 0 then s.2 else s.2.tail)) (n, l)
      = (n - m.length, l.drop (min n m.length)) := by
  induction m generalizing n l with
  | nil => simp
  | cons e m ih =>
    rw [List.foldl_cons, ih]
    cases n with
    | zero => simp
    | succ n => simp

private theorem drop_min_length {β : Type} (n : ℕ) (l : List β) : l.drop (min n l.length) = l.drop n := by
  rcases Nat.le_total n l.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]

def drop {n : α → ℕ} {l : α → List β} (hn : NumberedPolyTWitness n) (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).drop (n x)) := by
  let h : NumberedPolyTWitness fun x => (l x).foldl
      (fun (s : ℕ × List β) (_ : β) => (s.1 - 1, if s.1 = 0 then s.2 else s.2.tail)) (n x, l x) := by
    refine foldl_add (g := fun _ (s : ℕ × List β) (_ : β) => (s.1 - 1, if s.1 = 0 then s.2 else s.2.tail))
      hl (prodMk hn hl) (prodMk (pred (fst (fst (snd id')))) (ite' (decide_eq (fst (fst (snd id'))) (const 0)) (snd (fst (snd id'))) (tail (snd (fst (snd id')))))) (PBWitness.const 0) ?_
    rintro x ⟨k, r⟩ e -
    have h1 : len (k - 1) ≤ len k := len_nat_mono (Nat.sub_le k 1)
    have h2 : len (if k = 0 then r else r.tail) ≤ len r := by
      split_ifs
      · exact le_rfl
      · rw [← List.drop_one]; exact len_drop_le r 1
    simp only [len_pair]
    omega
  exact h.snd.congr fun x => by rw [foldl_drop, drop_min_length]


def getElem? {n : α → Nat} {l : α → List β} (hl : NumberedPolyTWitness l)
    (hn : NumberedPolyTWitness n) : NumberedPolyTWitness (fun x => (l x)[n x]?) :=
  (head? (drop hn hl)).congr fun x => List.head?_drop

def takeWhile {f : α → β → Bool} {l : α → List β}
    (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2)
    (hl : NumberedPolyTWitness l) : NumberedPolyTWitness (fun x => (l x).takeWhile (f x)) := by
  obtain ⟨s, hs, _, hls⟩ := len_bound hl
  let h : NumberedPolyTWitness (fun x => (l x).foldr (fun e c => bif f x e then e :: c else []) []) := by
    refine foldr_add (g := fun x e c => bif f x e then e :: c else []) hl (const [])
      (cond' (comp₂ hf (fst id') (fst (snd id')))
        (cons' (fst (snd id')) (snd (snd id'))) (const []))
      (hs.add (PBWitness.const 2)) ?_
    intro x c e he
    have := (len_le_of_mem he).trans (hls x)
    cases f x e
    · simp only [cond_false, len_nil]; omega
    · simp only [cond_true, len_cons]; omega
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih =>
      rw [List.foldr_cons, ih]
      cases hfe : f x e <;> simp [hfe]

end Groundwork.NumberedPolyTWitness
