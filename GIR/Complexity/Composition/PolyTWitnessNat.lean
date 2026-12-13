/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import GIR.Complexity.Composition.PolyTWitnessListMore
import ToTuring.Lib.Nat1

/-! Polynomial time for binary numbers: digits, predecessor, sum, difference, comparison, min, max,
equality (`EqTWitness ℕ`).

A number is written as the list of its binary digits, so a function into ℕ is polynomial-time as
soon as some word of digits of
its value is (`ofBits`; `PolyT.bitsTrim` cuts off the leading zeros). Sum and difference are one and the
same walk, `PolyT.bitRun`, computed
as a fold of `PolyT.bitStep`: it goes through two words from the lowest digit and passes on a carry (or a
borrow); the last borrow of
a difference decides the comparison. -/

namespace Groundwork.PolyTWitness

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

def of_bits {f : α → ℕ} (hf : PolyTWitness fun x => Nat.bits (f x)) : PolyTWitness f :=
  of_wd hf id (fun _ => rfl) (fun _ => rfl)

def bitsTrim' {w : α → List Bool} (hw : PolyTWitness w) : PolyTWitness (fun x => PolyT.bitsTrim (w x)) := by
  obtain ⟨t, ht, _, hl⟩ := len_bound hw
  refine foldr (g := fun _ b r => bif !b && r.isEmpty then [] else b :: r) hw (const [])
    (cond' (and' (not' (fst (snd id'))) (isEmpty (snd (snd id')))) (const [])
      (cons' (fst (snd id')) (snd (snd id')))) ht (fun x k => ?_)
  refine le_trans ?_ (hl x)
  have h := PolyT.length_bitsTrim_le ((w x).drop k)
  have h' : ((w x).drop k).length ≤ (w x).length := by simp
  change len (PolyT.bitsTrim ((w x).drop k)) ≤ _
  rw [len_bools, len_bools]
  omega

def bits {f : α → ℕ} (hf : PolyTWitness f) :
    PolyTWitness (fun x => Nat.bits (f x)) :=
  of_wd hf id (fun _ => rfl) (fun _ => rfl)

def ofBits {w : α → List Bool} (hw : PolyTWitness w) :
    PolyTWitness (fun x => (w x).foldr Nat.bit 0) :=
  of_bits ((bitsTrim' hw).congr fun x => (PolyT.bits_bval (w x)).symm)

def bval' {w : α → List Bool} (hw : PolyTWitness w) : PolyTWitness (fun x => PolyT.bval (w x)) := ofBits hw

def bitRun' {φ : Bool × Bool × Bool → Bool × Bool} (hφ : PolyTWitness φ) {L u v : α → List Bool} {c : α → Bool}
    (hL : PolyTWitness L) (hc : PolyTWitness c) (hu : PolyTWitness u) (hv : PolyTWitness v) :
    PolyTWitness (fun x => PolyT.bitRun φ (L x) (c x) (u x) (v x)) := by
  let h : PolyTWitness (fun x => (L x).foldl (fun s _ => PolyT.bitStep φ s) (c x, u x, v x, [])) := by
    refine foldl_add (g := fun _ s _ => PolyT.bitStep φ s) hL (prodMk hc (prodMk hu (prodMk hv (const [])))) ?_ (PBWitness.const 3) ?_
    · let state : PolyTWitness (fun p : α × (Bool × List Bool × List Bool × List Bool) × Bool => p.2.1) := fst (snd id')
      let u' := fst (snd state)
      let v' := fst (snd (snd state))
      let r := comp hφ (prodMk (fst state) (prodMk (headD u' (const false)) (headD v' (const false))))
      let ut : PolyTWitness (fun p : α × (Bool × List Bool × List Bool × List Bool) × Bool => p.2.1.2.1.tail) := tail u'
      let vt : PolyTWitness (fun p : α × (Bool × List Bool × List Bool × List Bool) × Bool => p.2.1.2.2.1.tail) := tail v'
      let out : PolyTWitness (fun p : α × (Bool × List Bool × List Bool × List Bool) × Bool => p.2.1.2.2.2) := snd (snd (snd state))
      let inp : PolyTWitness (fun p : (α × (Bool × List Bool × List Bool × List Bool) × Bool) × (Bool × Bool) => p.1) := fst id'
      let ut' := comp ut inp
      let vt' := comp vt inp
      let out' := comp out inp
      let hk : PolyTWitness (fun p : (α × (Bool × List Bool × List Bool × List Bool) × Bool) × (Bool × Bool) =>
          (p.2.1, p.1.2.1.2.1.tail, p.1.2.1.2.2.1.tail, p.2.2 :: p.1.2.1.2.2.2)) :=
        prodMk (fst (snd id')) (prodMk (ut')
          (prodMk (vt')
            (cons' (snd (snd id')) (out'))))
      let pair := prodMk id' r
      let step := comp hk pair
      exact step
    · intro x s e he
      have hb : ∀ b : Bool, len b = 1 := fun _ => rfl
      obtain ⟨c, u, v, out⟩ := s
      simp only [PolyT.bitStep, len_pair, len_bools, hb, List.length_tail, List.length_cons]
      omega
  let h2 := comp (prodMk (fst id') (reverse (snd (snd (snd id'))))) h
  refine h2.congr fun x => ?_
  obtain ⟨h1, h2⟩ := PolyT.foldl_bitStep φ (L x) (c x) (u x) (v x) []
  rw [h1, h2]; simp

def add_aux {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) : PolyTWitness (fun x => f x + g x) := by
  let hφ : PolyTWitness PolyT.addφ :=
    (prodMk (or' (or' (and' (fst id') (fst (snd id'))) (and' (fst id') (snd (snd id'))))
      (and' (fst (snd id')) (snd (snd id')))) (xor' (xor' (fst id') (fst (snd id'))) (snd (snd id')))).congr
      (fun p => by rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl)
  let h := bitRun' hφ (L := fun p : ℕ × ℕ => false :: (Nat.bits p.1 ++ Nat.bits p.2)) (c := fun _ => false)
    (u := fun p => Nat.bits p.1) (v := fun p => Nat.bits p.2)
    (cons' (const false) (append (bits (fst id')) (bits (snd id')))) (const false)
    (bits (fst id')) (bits (snd id'))
  exact (comp (bval' (snd h)) (prodMk hf hg)).congr fun x => PolyT.bval_addRun (f x) (g x)

def subRun' {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => PolyT.subRun (f x) (g x)) := by
  let hφ : PolyTWitness PolyT.subφ :=
    (prodMk (or' (and' (not' (fst (snd id'))) (or' (snd (snd id')) (fst id')))
      (and' (snd (snd id')) (fst id'))) (xor' (xor' (fst id') (fst (snd id'))) (snd (snd id')))).congr
      (fun p => by rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl)
  let h := bitRun' hφ (L := fun p : ℕ × ℕ => Nat.bits p.1 ++ Nat.bits p.2) (c := fun _ => false)
    (u := fun p => Nat.bits p.1) (v := fun p => Nat.bits p.2)
    (append (bits (fst id')) (bits (snd id'))) (const false) (bits (fst id')) (bits (snd id'))
  exact comp h (prodMk hf hg)

def sub_aux {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) : PolyTWitness (fun x => f x - g x) := by
  let h := subRun' hf hg
  let h2 : PolyTWitness (fun x => bif (PolyT.subRun (f x) (g x)).1 then 0 else PolyT.bval (PolyT.subRun (f x) (g x)).2) := comp (cond' (fst id') (const 0) (bval' (snd id'))) h
  refine h2.congr fun x => ?_
  obtain ⟨h1, h3⟩ := PolyT.subRun_spec (f x) (g x)
  cases hc : (PolyT.subRun (f x) (g x)).1
  · simpa using h3 hc
  · rw [hc] at h1
    have : f x < g x := by simpa using h1.symm
    simp only [Bool.cond_true]; omega

def pred {f : α → ℕ} (hf : PolyTWitness f) :
    PolyTWitness (fun x => f x - 1) := sub_aux hf (const 1)

def add {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x + g x) := add_aux hf hg

def sub {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x - g x) := sub_aux hf hg

def decide_le {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => decide (f x ≤ g x)) := by
  refine (not' (fst (subRun' hg hf))).congr fun x => ?_
  rw [(PolyT.subRun_spec (g x) (f x)).1]
  by_cases h : f x ≤ g x
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

def decide_lt {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => decide (f x < g x)) :=
  (fst (subRun' hf hg)).congr fun x => (PolyT.subRun_spec (f x) (g x)).1

def min' {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => min (f x) (g x)) := by
  let h : PolyTWitness (fun x => if f x ≤ g x then f x else g x) := ite' (decide_le hf hg) hf hg
  exact h.congr fun x => (Nat.min_def ..).symm

def max' {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => max (f x) (g x)) := by
  let h : PolyTWitness (fun x => if f x ≤ g x then g x else f x) := ite' (decide_le hf hg) hg hf
  exact h.congr fun x => (Nat.max_def ..).symm

instance : EqTWitness ℕ := ⟨by
  let h : PolyTWitness (fun p : ℕ × ℕ => decide (Nat.bits p.1 = Nat.bits p.2)) := decide_eq (bits (fst id')) (bits (snd id'))
  refine h.congr fun p => ?_
  refine decide_eq_decide.mpr ⟨fun e => ?_, fun e => by rw [e]⟩
  rw [← PolyT.bval_bits p.1, e, PolyT.bval_bits]⟩

end Groundwork.PolyTWitness
