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

def of_bits {f : α → ℕ} (hf : PolyTWitness fun x => Nat.bits (f x)) : PolyTWitness f := hf

def bits {f : α → ℕ} (hf : PolyTWitness f) :
    PolyTWitness (fun x => Nat.bits (f x)) := hf

def ofBits {w : α → List Bool} (hw : PolyTWitness w) :
    PolyTWitness (fun x => (w x).foldr Nat.bit 0) :=
  of_bits ((PolyT.bitsTrim' hw).congr fun x => (PolyT.bits_bval (w x)).symm)

def add_aux {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) : PolyTWitness (fun x => f x + g x) := by
  let hφ : PolyTWitness PolyT.addφ :=
    prodMk (or' (or' (and' (fst id') (fst (snd id'))) (and' (fst id') (snd (snd id'))))
      (and' (fst (snd id')) (snd (snd id')))) (xor' (xor' (fst id') (fst (snd id'))) (snd (snd id')))
  have h := PolyT.bitRun' hφ (L := fun x => false :: (Nat.bits (f x) ++ Nat.bits (g x))) (c := fun _ => false)
    (u := fun x => Nat.bits (f x)) (v := fun x => Nat.bits (g x)) (cons' (const false) (append (bits hf) (bits hg))) (const false) (bits hf) (bits hg)
  exact (PolyT.bval' (snd h)).congr fun x => PolyT.bval_addRun (f x) (g x)

def sub_aux {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) : PolyTWitness (fun x => f x - g x) := by
  have h := PolyT.subRun' hf hg
  let h2 : PolyTWitness (fun x => bif (PolyT.subRun (f x) (g x)).1 then 0 else PolyT.bval (PolyT.subRun (f x) (g x)).2) := cond' (fst h) (const 0) (bval' (snd h))
  refine h2.congr fun x => ?_
  obtain ⟨h1, h3⟩ := PolyT.subRun_spec (f x) (g x)
  cases hc : (PolyT.subRun (f x) (g x)).1
  · simpa using h3 hc
  · rw [hc] at h1
    have : f x < g x := by simpa using h1.symm
    simp only [cond_true]; omega

def pred {f : α → ℕ} (hf : PolyTWitness f) :
    PolyTWitness (fun x => f x - 1) := sub_aux hf (const 1)

def add {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x + g x) := add_aux hf hg

def sub {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x - g x) := sub_aux hf hg

def decide_le {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => decide (f x ≤ g x)) := by
  refine (not' (fst (PolyT.subRun' hg hf))).congr fun x => ?_
  rw [(PolyT.subRun_spec (g x) (f x)).1]
  by_cases h : f x ≤ g x
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

def decide_lt {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => decide (f x < g x)) :=
  (fst (PolyT.subRun' hf hg)).congr fun x => (PolyT.subRun_spec (f x) (g x)).1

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
