/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import GIR.Complexity.Composition.PolyTWitnessCases
import ToTuring.Closure.Fold

/-! Witness-preserving folds reuse the certified loop and require explicit
polynomial witnesses for all intermediate state lengths. -/
namespace Groundwork.PolyTWitness
open TM Turing
variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

private abbrev DFr := DeferredFrag (fun _ : Stk => Sym) (Option Sym)

/-- Identical loop instructions, without materializing the body label enumeration. -/
private def deferredFoldLoop (P : DFr) : DFr :=
  let lift := DeferredFrag.ofFrag
  DeferredFrag.loop PolyT.foldHead
    (((((( (lift (mv .main .a)).seq (lift (mv .main .b))).seq (lift pop1)).seq
      (lift (mv .a .main))).seq (lift consF)).seq P).seq (lift (mv .b .main)))

private theorem deferredFoldLoop_force (P : DFr) :
    (deferredFoldLoop P).force = PolyT.foldLoop P.force := by
  simp only [deferredFoldLoop, DeferredFrag.force_loop, DeferredFrag.force_seq,
    DeferredFrag.force_ofFrag, PolyT.foldLoop, PolyT.foldBody]

/-- The fold: if l, a and g are polynomial-time and a polynomial in len x bounds the lengths of all
intermediate values,
then x ↦ (l x).foldl (g x) (a x) is polynomial-time. -/
def foldl {l : α → List ε} {a : α → γ} {g : α → γ → ε → γ} (hl : PolyTWitness l) (ha : PolyTWitness a)
    (hg : PolyTWitness fun p : α × γ × ε => g p.1 p.2.1 p.2.2)
    {tB : Nat → Nat} (htB : PBWitness tB)
    (hB : ∀ x (k : ℕ), len (((l x).take k).foldl (g x) (a x)) ≤ tB (len x)) :
    PolyTWitness (fun x => (l x).foldl (g x) (a x)) := by
  -- the step on states (x, c), the start, the end
  let hh : PolyTWitness fun p : ε × α × γ => (p.2.1, g p.2.1 p.2.2 p.1) :=
    prodMk (fst (snd id')) (comp (g := fun p : ε × α × γ => (p.2.1, p.2.2, p.1)) hg
      (prodMk (fst (snd id')) (prodMk (snd (snd id')) (fst id'))))
  let h0 : PolyTWitness fun x => (l x, (x, a x)) := prodMk hl (prodMk id' ha)
  let h1 : PolyTWitness fun s : α × γ => s.2 := snd id'
  let P := hh.deferred
  let Q := h0.deferred
  let Z := h1.deferred
  let t := hh.timeBound
  let q := h0.outputBound
  let u := h0.timeBound
  let z := h1.timeBound
  let htp := hh.timePolynomial
  let hqp := h0.outputPolynomial
  let hup := h0.timePolynomial
  let hzp := h1.timePolynomial
  let htm := resourceMonomial_mono hh.timeParameters
  let hzm := resourceMonomial_mono h1.timeParameters
  let hP := hh.runsSeparate
  let hQ := h0.runsSeparate
  let hZ := h1.runsSeparate
  let hQl := h0.lengthSeparate
  refine PolyTWitness.ofDeferred (((Q.seq (DeferredFrag.ofFrag unconsF)).seq (deferredFoldLoop P)).seq Z)
    (t := fun n => u n + (2 * q n + 6) + (q n * PolyT.roundT t (q n) (n + tB n + 2) + 1) + z (n + tB n + 2)) (s := tB)
    ?_ htB (fun x M A B N => ?_) (fun x => by simpa using hB x (l x).length)
  · unfold PolyT.roundT
    let hb : PBWitness fun n => n + tB n + 2 := (PBWitness.id'.add htB).add (PBWitness.const 2)
    exact (((hup.add (((PBWitness.const 2).mul hqp).add (PBWitness.const 6))).add ((hqp.mul (((((PBWitness.const 6).mul hqp).add
      ((PBWitness.const 2).mul hb)).add (PBWitness.const 12)).add (htp.comp ((hqp.add hb).add (PBWitness.const 2))))).add (PBWitness.const 1)))).add
      (hzp.comp hb)
  · simp only [P,Q,Z,DeferredFrag.force_seq, DeferredFrag.force_ofFrag, deferredFoldLoop_force]
    have hlen : len (l x, (x,a x)) ≤ q (len x) := hQl x
    rw [len_pair, len_pair] at hlen
    have c1 := hQ x M A B N
    have c2 := unconsF_within (Enc.toV (l x)) (Enc.toV (x, a x)) M A B N
    have hst : ∀ k, len (((l x).take k).foldl (fun (s : α × γ) e => (s.1, g s.1 s.2 e)) (x, a x)) ≤ len x + tB (len x) + 2 := by
      intro k
      rw [PolyT.foldl_ctx, len_pair]
      have := hB x k
      omega
    have c3 := PolyT.foldLoop_within (h := fun p : ε × α × γ => (p.2.1, g p.2.1 p.2.2 p.1)) htm hP (q (len x))
      (len x + tB (len x) + 2) M A B N (l x) (x, a x) (by omega) hst
    rw [PolyT.foldl_ctx] at c3
    have c4 := hZ (x, (l x).foldl (g x) (a x)) M A B N
    refine (((c1.seq c2).seq c3).seq c4).mono ?_
    have e1 : (code (Enc.toV (l x))).length = len (l x) := rfl
    have e2 : (code (Enc.toV (x, a x))).length = len (x, a x) := rfl
    have e3 : z (len (x, (l x).foldl (g x) (a x))) ≤ z (len x + tB (len x) + 2) := hzm (by
      rw [len_pair]; have := hB x (l x).length; simp only [List.take_length] at this; omega)
    have e4 : (l x).length * PolyT.roundT t (q (len x)) (len x + tB (len x) + 2) ≤
        q (len x) * PolyT.roundT t (q (len x)) (len x + tB (len x) + 2) :=
      Nat.mul_le_mul_right _ ((length_le_len _).trans (by omega))
    rw [e1, e2, len_pair]
    dsimp only [t,q,u,z,timeBound,outputBound] at hlen e3 e4 ⊢
    omega

/-- The additive prefix-length law is independent of the compiler witness family.
The caller selects its own list and initial-state envelopes. -/
theorem foldl_add_length_bound {l : α → List ε} {a : α → γ}
    {g : α → γ → ε → γ} {b tl ta : Nat → Nat}
    (hll : ∀ x, len (l x) ≤ tl (len x)) (hla : ∀ x, len (a x) ≤ ta (len x))
    (hB : ∀ x c, ∀ e ∈ l x, len (g x c e) ≤ len c + b (len x))
    (x : α) (k : Nat) :
    len (((l x).take k).foldl (g x) (a x)) ≤ ta (len x) + tl (len x) * b (len x) := by
  have key : ∀ (r : List ε) (c : γ), (∀ e ∈ r, e ∈ l x) → len (r.foldl (g x) c) ≤ len c + r.length * b (len x) := by
    intro r
    induction r with
    | nil => intro c _; simp
    | cons e r ih =>
      intro c hr
      have h1 := ih (g x c e) fun e' he' => hr e' (List.mem_cons_of_mem _ he')
      have h2 := hB x c e (hr e List.mem_cons_self)
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
      omega
  have h1 := key ((l x).take k) (a x) fun e he => List.mem_of_mem_take he
  have h2 : ((l x).take k).length * b (len x) ≤ tl (len x) * b (len x) :=
    Nat.mul_le_mul_right _ (((List.length_take_le' _ _).trans (length_le_len _)).trans (hll x))
  have h3 : len (a x) ≤ ta (len x) := hla x
  change _ ≤ ta (len x) + tl (len x) * b (len x)
  omega

/-- The fold when every step adds at most b(len x) to the length, b a polynomial bound. -/
def foldl_add {l : α → List ε} {a : α → γ} {g : α → γ → ε → γ} (hl : PolyTWitness l) (ha : PolyTWitness a)
    (hg : PolyTWitness fun p : α × γ × ε => g p.1 p.2.1 p.2.2)
    {b : Nat → Nat} (hb : PBWitness b)
    (hB : ∀ x c, ∀ e ∈ l x, len (g x c e) ≤ len c + b (len x)) :
    PolyTWitness (fun x => (l x).foldl (g x) (a x)) := by
  let tl := hl.outputBound
  let ta := ha.outputBound
  let htl := hl.outputPolynomial
  let hta := ha.outputPolynomial
  let hll := hl.lengthSeparate
  let hla := ha.lengthSeparate
  refine foldl hl ha hg (hta.add (htl.mul hb)) (fun x k => ?_)
  exact foldl_add_length_bound hll hla hB x k

end Groundwork.PolyTWitness
