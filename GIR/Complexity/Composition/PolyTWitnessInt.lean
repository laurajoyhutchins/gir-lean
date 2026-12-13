/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import GIR.Complexity.Composition.PolyTWitnessNatProduct
import ToTuring.Lib.Int

/-! Polynomial time: integers, as a sign and an absolute value. The word of an integer is the word
of the pair
(negative?, absolute value), so every operation on integers is an operation on such pairs. -/

namespace Groundwork.PolyTWitness

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

def rep {f : α → ℤ} (hf : PolyTWitness f) : PolyTWitness (fun x => (PolyT.sgn (f x), (f x).natAbs)) :=
  of_wd hf id (fun _ => rfl) fun _ => rfl

def sgn' {f : α → ℤ} (hf : PolyTWitness f) : PolyTWitness (fun x => PolyT.sgn (f x)) :=
  (rep hf).fst

def natAbs {f : α → ℤ} (hf : PolyTWitness f) :
    PolyTWitness (fun x => (f x).natAbs) :=
  (rep hf).snd

def mkZ' {s : α → Bool} {n : α → ℕ} (hs : PolyTWitness s) (hn : PolyTWitness n) :
    PolyTWitness (fun x => PolyT.mkZ (s x) (n x)) := by
  let h : PolyTWitness (fun x => (s x && decide (n x ≠ 0), n x)) :=
    comp (prodMk (and' (fst id') (decide_ne (snd id') (const 0))) (snd id')) (prodMk hs hn)
  refine of_wd h id (fun _ => rfl) fun x => ?_
  rw [wd_int]
  change wd (PolyT.sgn (PolyT.mkZ (s x) (n x)), (PolyT.mkZ (s x) (n x)).natAbs) = _
  rw [PolyT.sgn_mkZ, PolyT.natAbs_mkZ]
  rfl

def natCast {f : α → ℕ} (hf : PolyTWitness f) :
    PolyTWitness (fun x => (f x : ℤ)) :=
  (mkZ' (const false) hf).congr fun _ => rfl

def toNat {f : α → ℤ} (hf : PolyTWitness f) :
    PolyTWitness (fun x => (f x).toNat) := by
  let h := cond' (sgn' hf) (const 0) (natAbs hf)
  refine h.congr fun x => ?_
  by_cases h0 : f x < 0 <;> simp only [PolyT.sgn, h0, decide_true, decide_false, Bool.cond_true, Bool.cond_false] <;> omega

def negZ {f : α → ℤ} (hf : PolyTWitness f) :
    PolyTWitness (fun x => - f x) := by
  let h := mkZ' (not' (sgn' hf)) (natAbs hf)
  refine h.congr fun x => ?_
  by_cases h0 : f x < 0 <;>
    simp only [PolyT.sgn, PolyT.mkZ, h0, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] <;> omega

def addZ {f g : α → ℤ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x + g x) := by
  let h : PolyTWitness (fun x => bif PolyT.sgn (f x) ^^ PolyT.sgn (g x) then
      (bif decide ((g x).natAbs ≤ (f x).natAbs) then PolyT.mkZ (PolyT.sgn (f x)) ((f x).natAbs - (g x).natAbs)
        else PolyT.mkZ (PolyT.sgn (g x)) ((g x).natAbs - (f x).natAbs))
      else PolyT.mkZ (PolyT.sgn (f x)) ((f x).natAbs + (g x).natAbs)) :=
    cond' (xor' (sgn' hf) (sgn' hg))
      (cond' (decide_le (natAbs hg) (natAbs hf))
        (mkZ' (sgn' hf) (sub (natAbs hf) (natAbs hg)))
        (mkZ' (sgn' hg) (sub (natAbs hg) (natAbs hf))))
      (mkZ' (sgn' hf) (add (natAbs hf) (natAbs hg)))
  exact h.congr fun x => PolyT.add_eq _ _

def subZ {f g : α → ℤ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x - g x) :=
  (addZ hf (negZ hg)).congr fun x => (sub_eq_add_neg (f x) (g x)).symm

def mulZ {f g : α → ℤ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x * g x) := by
  let h := mkZ' (xor' (sgn' hf) (sgn' hg)) (mul (natAbs hf) (natAbs hg))
  exact h.congr fun x => PolyT.mul_eq _ _

def decide_ltZ {f g : α → ℤ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => decide (f x < g x)) :=
  (sgn' (subZ hf hg)).congr fun x => by
    simp only [PolyT.sgn, decide_eq_decide]
    omega

def decide_leZ {f g : α → ℤ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => decide (f x ≤ g x)) :=
  (not' (sgn' (subZ hg hf))).congr fun x => by
    by_cases h : f x ≤ g x
    · have h' : ¬ (g x - f x < 0) := by omega
      simp [PolyT.sgn, h, h']
    · have h' : g x - f x < 0 := by omega
      simp [PolyT.sgn, h, h']

instance : EqTWitness ℤ := ⟨by
  let h : PolyTWitness (fun p : ℤ × ℤ => decide ((PolyT.sgn p.1, p.1.natAbs) = (PolyT.sgn p.2, p.2.natAbs))) :=
    decide_eq (rep (fst id')) (rep (snd id'))
  refine h.congr fun p => ?_
  simp only [PolyT.sgn, Prod.mk.injEq, decide_eq_decide]
  omega⟩

end Groundwork.PolyTWitness
