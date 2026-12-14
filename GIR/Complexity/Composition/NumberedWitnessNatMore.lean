/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Numbered counterpart of the existing arithmetic witness work, PR #272,
commit ce396dcd82cc4b54272f20025a89d3a134d6309e.
-/
import GIR.Complexity.Composition.NumberedWitnessNat
import GIR.Complexity.Composition.PolyTWitnessNatMore
import ToTuring.Lib.List3

namespace Groundwork.NumberedPolyTWitness

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

/-! Helpers: how the number of binary digits grows, and the folds that compute the functions below. -/

/-- The length of a list, in binary: a fold that adds 1 for every element. -/
def length {l : α → List β} (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).length) := by
  let h : NumberedPolyTWitness (fun x => (l x).foldl (fun c _ => c + 1) 0) := by
    refine foldl_add (g := fun _ c _ => c + 1) hl (const 0) (add (fst (snd id')) (const 1)) (PBWitness.const 3) ?_
    intro x c e _
    show len (c + 1) ≤ len c + 3
    have := PolyTWitness.size_succ_le c
    rw [len_nat, len_nat]
    omega
  exact h.congr fun x => by rw [PolyTWitness.foldl_succ_eq, Nat.zero_add]

/-- The number of binary digits of a number: the length of its list of digits. -/
def size' {f : α → ℕ} (hf : NumberedPolyTWitness f) :
    NumberedPolyTWitness (fun x => Nat.size (f x)) :=
  (length (bits hf)).congr fun x => Nat.size_eq_bits_len (f x)

/-- The binary logarithm, rounded down: the number of binary digits minus 1. -/
def log2' {f : α → ℕ} (hf : NumberedPolyTWitness f) :
    NumberedPolyTWitness (fun x => Nat.log2 (f x)) :=
  (pred (size' hf)).congr fun x => (PolyTWitness.log2_eq_size_sub (f x)).symm

/-- Bit number `g x` of `f x`: a fold over the binary digits that carries the position and the bit
found so far. -/
def testBit {f g : α → ℕ} (hf : NumberedPolyTWitness f) (hg : NumberedPolyTWitness g) :
    NumberedPolyTWitness (fun x => (f x).testBit (g x)) := by
  let h : NumberedPolyTWitness (fun x => (Nat.bits (f x)).foldl
      (fun (s : ℕ × Bool) e => (s.1 + 1, if s.1 = g x then e else s.2)) (0, false)) := by
    refine foldl_add (g := fun x (s : ℕ × Bool) e => (s.1 + 1, if s.1 = g x then e else s.2)) (bits hf) (const (0, false))
      (prodMk (add (fst (fst (snd id'))) (const 1))
        (ite' (decide_eq (fst (fst (snd id'))) (comp hg (fst id')))
          (snd (snd id')) (snd (fst (snd id'))))) (PBWitness.const 3) ?_
    rintro x ⟨c, r⟩ e _
    show len (c + 1, if c = g x then e else r) ≤ len (c, r) + 3
    have := PolyTWitness.size_succ_le c
    have hb : ∀ b : Bool, len b = 1 := fun _ => rfl
    rw [len_pair, len_pair, len_nat, len_nat, hb, hb]
    omega
  refine (snd h).congr fun x => ?_
  rw [PolyTWitness.foldl_testBit_eq, Nat.testBit_eq_inth]
  simp [List.getI_eq_getElem?_getD]

/-- The sum of a list of numbers: a fold that adds the elements. -/
def sum {l : α → List ℕ} (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).sum) := by
  obtain ⟨_, t, ht, -, -, hlen⟩ := hl.elim
  let h : NumberedPolyTWitness (fun x => (l x).foldl (fun c e => c + e) 0) := by
    refine foldl_add (g := fun _ c e => c + e) hl (const 0) (add (fst (snd id')) (snd (snd id')))
      (ht.add (PBWitness.const 1)) ?_
    intro x c e he
    show len (c + e) ≤ len c + (t (len x) + 1)
    have h1 := len_le_of_mem he
    have h2 := hlen x
    have h3 := PolyTWitness.size_add_le c e
    rw [len_nat] at h1
    rw [len_nat, len_nat]
    omega
  exact h.congr fun x => by rw [PolyTWitness.foldl_add_eq, Nat.zero_add]

/-- The number of elements that pass a test: the length of the filtered list. -/
def countP {f : α → β → Bool} {l : α → List β} (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2) (hl : NumberedPolyTWitness l) :
    NumberedPolyTWitness (fun x => (l x).countP (f x)) :=
  (length (filter hf hl)).congr fun _ => List.countP_eq_length_filter.symm

/-- The number of occurrences of an element: `countP` with the test of equality (`BEq` as for
`NumberedPolyTWitness.beq'`). -/
def count [DecidableEq β] [NumberedEqT β] [BEq β] [LawfulBEq β] {l : α → List β} {b : α → β} (hb : NumberedPolyTWitness b)
    (hl : NumberedPolyTWitness l) : NumberedPolyTWitness (fun x => (l x).count (b x)) :=
  (countP (f := fun x e => decide (e = b x)) (decide_eq (snd id') (comp hb (fst id'))) hl).congr fun x => by
    rw [List.count]
    exact congrArg (fun p => List.countP p (l x)) (funext fun e => (beq_eq_decide e (b x)).symm)

/-- The index of the first occurrence of an element (the length of the list if there is none): a
fold from the right (`BEq` as
for `NumberedPolyTWitness.beq'`). -/
def idxOf [DecidableEq β] [NumberedEqT β] [BEq β] [LawfulBEq β] {l : α → List β} {b : α → β} (hb : NumberedPolyTWitness b)
    (hl : NumberedPolyTWitness l) : NumberedPolyTWitness (fun x => (l x).idxOf (b x)) := by
  obtain ⟨_, t, ht, -, -, hlen⟩ := hl.elim
  let h : NumberedPolyTWitness (fun x => (l x).foldr (fun e c => if e = b x then 0 else c + 1) 0) := by
    refine foldr (g := fun x e c => if e = b x then 0 else c + 1) hl (const 0)
      (ite' (decide_eq (fst (snd id')) (comp hb (fst id'))) (const 0)
        (add (snd (snd id')) (const 1)))
      (((PBWitness.const 3).mul ht).add (PBWitness.const 2)) ?_
    intro x k
    show len (((l x).drop k).foldr (fun e c => if e = b x then 0 else c + 1) 0) ≤ 3 * t (len x) + 2
    rw [PolyTWitness.foldr_idxOf_eq, len_nat]
    have h1 : ((l x).drop k).idxOf (b x) ≤ ((l x).drop k).length := List.idxOf_le_length
    have h2 : ((l x).drop k).length ≤ (l x).length := by rw [List.length_drop]; omega
    have h3 := PolyTWitness.size_le_self (((l x).drop k).idxOf (b x))
    have h4 := length_le_len (l x)
    have h5 := hlen x
    omega
  exact h.congr fun x => PolyTWitness.foldr_idxOf_eq (b x) (l x)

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
  (head? (drop hn hl)).congr fun _x => List.head?_drop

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
    · simp only [Bool.cond_false, len_nil]; omega
    · simp only [Bool.cond_true, len_cons]; omega
  exact h.congr fun x => by induction l x with
    | nil => rfl
    | cons e r ih =>
      rw [List.foldr_cons, ih]
      cases hfe : f x e <;> simp [hfe]


end Groundwork.NumberedPolyTWitness
