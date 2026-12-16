/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import GIR.Complexity.Composition.PolyTWitnessNatMore
import ToTuring.Lib.Nat2

/-! Polynomial time for binary numbers: product, quotient, remainder, powers. Product, quotient and
remainder are each one fold
over the binary digits, and a power with a unary exponent is one fold over a list of that length. In
every round the
intermediate values grow by at most a polynomial in the length of the input. -/

namespace Groundwork.PolyTWitness

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

abbrev UnaryWitness {α : Type} [Enc α] (f : α → Nat) :=
  PolyTWitness (fun x => List.replicate (f x) ())

def mul {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x * g x) := by
  let t := hf.outputBound
  let ht := hf.outputPolynomial
  let hlen (x : α) : len (f x) ≤ t (len x) := hf.lengthSeparate x
  let h : PolyTWitness (fun x => (Nat.bits (g x)).reverse.foldl (fun acc b => acc + acc + bif b then f x else 0) 0) := by
    refine foldl_add (l := fun x => (Nat.bits (g x)).reverse) (a := fun _ => 0)
      (g := fun x acc b => acc + acc + bif b then f x else 0) (reverse (bits hg)) (const 0)
      (add (add (fst (snd id')) (fst (snd id')))
        (cond' (snd (snd id')) (comp hf (fst id')) (const 0)))
      (ht.add (PBWitness.const 4)) (fun x c e _ => ?_)
    have h1 := PolyT.len_dbl_add_le c (bif e then f x else 0)
    have h2 : len (bif e then f x else 0) ≤ len (f x) := len_nat_mono (by cases e <;> simp)
    have h3 := hlen x
    show len (c + c + bif e then f x else 0) ≤ len c + (t (len x) + 4)
    omega
  exact h.congr fun x => by rw [List.foldl_reverse]; exact PolyT.foldr_bits_mul _ _

def divFold {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => (Nat.bits (f x)).reverse.foldl (PolyT.divStep (g x)) (0, 0)) := by
  refine foldl_add (l := fun x => (Nat.bits (f x)).reverse) (a := fun _ => ((0, 0) : ℕ × ℕ))
    (g := fun x => PolyT.divStep (g x)) (reverse (bits hf)) (const (0, 0)) ?_
    (PBWitness.const 6) (fun x c e _ => PolyT.len_divStep_le _ _ _)
  let d := comp hg (fst (id' (α := α × (Nat × Nat) × Bool)))
  let q := fst (fst (snd (id' (α := α × (Nat × Nat) × Bool))))
  let r := snd (fst (snd (id' (α := α × (Nat × Nat) × Bool))))
  let b := snd (snd (id' (α := α × (Nat × Nat) × Bool)))
  let q2 := add q q
  let r2 := add (add r r) (toNat' b)
  exact ite' (decide_le d r2) (prodMk (add q2 (const 1)) (sub r2 d)) (prodMk q2 r2)

/-- A single division scan produces both quotient and remainder, also at divisor zero. -/
def divMod {f g : α → Nat} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => (f x / g x, f x % g x)) := by
  let w := divFold hf hg
  let h : PolyTWitness (fun x => if g x = 0 then (0,f x) else
      (Nat.bits (f x)).reverse.foldl (PolyT.divStep (g x)) (0,0)) :=
    ite' (decide_eq hg (const 0)) (prodMk (const 0) hf) w
  refine h.congr fun x => ?_
  split_ifs with hz
  · rw [hz, Nat.div_zero, Nat.mod_zero]
  · rw [List.foldl_reverse, PolyT.foldr_bits_divStep (Nat.pos_of_ne_zero hz)]

def div {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x / g x) := by
  let h := divFold hf hg
  let h' : PolyTWitness (fun x => if g x = 0 then 0 else ((Nat.bits (f x)).reverse.foldl (PolyT.divStep (g x)) (0, 0)).1) := ite' (decide_eq hg (const 0)) (const 0) (fst h)
  refine h'.congr fun x => ?_
  split_ifs with h0
  · rw [h0, Nat.div_zero]
  · rw [List.foldl_reverse, PolyT.foldr_bits_divStep (Nat.pos_of_ne_zero h0)]

def mod {f g : α → ℕ} (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => f x % g x) := by
  let h := divFold hf hg
  let h' : PolyTWitness (fun x => if g x = 0 then f x else ((Nat.bits (f x)).reverse.foldl (PolyT.divStep (g x)) (0, 0)).2) := ite' (decide_eq hg (const 0)) hf (snd h)
  refine h'.congr fun x => ?_
  split_ifs with h0
  · rw [h0, Nat.mod_zero]
  · rw [List.foldl_reverse, PolyT.foldr_bits_divStep (Nat.pos_of_ne_zero h0)]

def pow_const {f : α → ℕ} (hf : PolyTWitness f) (k : ℕ) :
    PolyTWitness (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using const (α := α) 1
  | succ k ih => simpa only [pow_succ] using mul ih hf

def pow_unary {b e : α → ℕ} (hb : PolyTWitness b) (he : UnaryWitness e) :
    PolyTWitness (fun x => b x ^ e x) := by
  let t := hb.outputBound
  let ht := hb.outputPolynomial
  let hlen (x : α) : len (b x) ≤ t (len x) := hb.lengthSeparate x
  let h : PolyTWitness (fun x => (List.replicate (e x) ()).foldl (fun acc _ => acc * b x) 1) := by
    refine foldl_add (l := fun x => List.replicate (e x) ()) (a := fun _ => 1)
      (g := fun x acc _ => acc * b x) he (const 1)
      (mul (fst (snd id')) (comp hb (fst id'))) ht (fun x c e _ => ?_)
    have h1 := PolyT.len_mul_le c (b x)
    have h3 := hlen x
    change len (c * b x) ≤ len c + t (len x)
    omega
  exact h.congr fun x => by rw [PolyT.foldl_replicate_mul, one_mul]

def two_pow {e : α → ℕ} (he : UnaryWitness e) :
    PolyTWitness (fun x => 2 ^ e x) :=
  pow_unary (const 2) he

def unary_min_length {q : α → ℕ} {l : α → List β} (hq : PolyTWitness q) (hl : PolyTWitness l) :
    UnaryWitness (fun x => min (q x) (l x).length) := by
  let h : PolyTWitness (fun x => (l x).foldl (fun (acc : List Unit) _ => if acc.length < q x then () :: acc else acc) []) := by
    refine foldl_add (l := l) (a := fun _ => ([] : List Unit))
      (g := fun x (acc : List Unit) _ => if acc.length < q x then () :: acc else acc) hl (const [])
      (ite' (decide_lt (length (fst (snd id'))) (comp hq (fst id')))
        (cons' (const ()) (fst (snd id'))) (fst (snd id')))
      (PBWitness.const 4) (fun x c e _ => ?_)
    split_ifs
    · simp only [len_units, List.length_cons]
      omega
    · omega
  refine h.congr fun x => ?_
  have := PolyT.foldl_count_min (q x) (l x) 0 (Nat.zero_le _)
  simpa using this

def div_pow {a b q : α → ℕ} (ha : PolyTWitness a) (hb : PolyTWitness b) (hq : PolyTWitness q) :
    PolyTWitness (fun x => a x / b x ^ q x) := by
  let hu : UnaryWitness (fun x => min (q x) (Nat.bits (a x)).length) := unary_min_length hq (bits ha)
  let h := div ha (pow_unary hb hu)
  exact h.congr fun x => by rw [Nat.size_eq_bits_len, PolyT.div_pow_min_size]

end Groundwork.PolyTWitness
