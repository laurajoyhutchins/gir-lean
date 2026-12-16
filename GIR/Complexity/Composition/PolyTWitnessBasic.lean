/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import GIR.Complexity.Composition.PolyTWitness
import ToTuring.EncLemmas

/-! Witness-preserving closure of `PolyTWitness` under identity, constants, composition, pairing, projections and
the constructors of
Option, sums and lists. These constructors retain the fragment and its resource witness as data. -/

namespace Groundwork.PolyTWitness

open TM Enc

variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

/-! The operations of the machine on the words of values. -/

section ops
variable (M A B N : List Sym)

private theorem dropW (x : α) : dropF.Within (st (wd x ++ M) A B N) (len x + 1) (st M A B N) :=
  dropF_within (toV x) M A B N

private theorem dupW (x : α) :
    dupF.Within (st (wd x ++ M) A B N) (3 * len x + 3) (st (wd x ++ (wd x ++ M)) A B N) :=
  dupF_within (toV x) M A B N

private theorem swapW (x : α) (y : β) :
    swapF.Within (st (wd x ++ (wd y ++ M)) A B N) (2 * (len x + len y) + 4) (st (wd y ++ (wd x ++ M)) A B N) :=
  swapF_within (toV x) (toV y) M A B N

private theorem consW (x : α) (y : β) :
    consF.Within (st (wd x ++ (wd y ++ M)) A B N) (2 * (len x + len y) + 6) (st (wd (x, y) ++ M) A B N) :=
  consF_within (toV x) (toV y) M A B N

private theorem unconsW (x : α) (y : β) :
    unconsF.Within (st (wd (x, y) ++ M) A B N) (2 * (len x + len y) + 6) (st (wd x ++ (wd y ++ M)) A B N) :=
  unconsF_within (toV x) (toV y) M A B N

end ops

/-- a·t + b is below a polynomial if t is. -/
private def pb_lin (a b : ℕ) {t : ℕ → ℕ} (ht : PBWitness t) : PBWitness fun n => a * t n + b :=
  ((PBWitness.const a).mul ht).add (PBWitness.const b)

def id' : PolyTWitness (fun x : α => x) :=
  PolyTWitness.ofCoded (pushW []) (fun _ => LabelCode.unit) (PBWitness.const 1) PBWitness.id' (fun x M A B N => pushW_within (wd x ++ M) A B N []) fun _ => le_rfl
/-- Drop x; push the word of b. -/
def const (b : β) : PolyTWitness (fun _ : α => b) :=
  PolyTWitness.ofCoded (dropF.seq (pushW (wd b)))
    (fun _ => LabelCode.sum LabelCode.move LabelCode.unit) (t := fun n => n + 1 + 1) (s := fun _ => len b)
    ((PBWitness.id'.add (PBWitness.const 1)).add (PBWitness.const 1)) (PBWitness.const _)
    (fun x M A B N => (dropW M A B N x).seq (pushW_within M A B N (wd b))) fun _ => le_rfl
/-- Run the fragment of g, then that of f. -/
def comp {f : β → γ} {g : α → β} (hf : PolyTWitness f) (hg : PolyTWitness g) : PolyTWitness (fun x => f (g x)) := by
  refine PolyTWitness.ofDeferred (hg.deferred.seq hf.deferred)
    (t := fun n => hg.timeBound n + hf.timeBound (hg.outputBound n))
    (s := fun n => hf.outputBound (hg.outputBound n))
    (hg.timePolynomial.add (hf.timePolynomial.comp hg.outputPolynomial))
    (hf.outputPolynomial.comp hg.outputPolynomial)
    (fun x M A B N => ?_) fun x => ?_
  · rw [DeferredFrag.force_seq]
    exact (hg.runsSeparate x M A B N).seq
      ((hf.runsSeparate (g x) M A B N).mono
        (resourceMonomial_mono hf.timeParameters (hg.lengthSeparate x)))
  · exact (hf.lengthSeparate (g x)).trans
      (resourceMonomial_mono hf.outputParameters (hg.lengthSeparate x))
/-- Duplicate x; f on the copy on top; exchange; g on x, now on top; exchange; make the pair. -/
def prodMk {f : α → β} {g : α → γ} (hf : PolyTWitness f) (hg : PolyTWitness g) : PolyTWitness (fun x => (f x, g x)) := by
  let P := hf.deferred
  let Q := hg.deferred
  let t := hf.timeBound
  let s := hg.timeBound
  let u := hf.outputBound
  let v := hg.outputBound
  let ht := hf.timePolynomial
  let hs := hg.timePolynomial
  let hu := hf.outputPolynomial
  let hv := hg.outputPolynomial
  refine PolyTWitness.ofDeferred ((((( (DeferredFrag.ofCodedFrag dupF (fun _ => LabelCode.dup)).seq P).seq (DeferredFrag.ofCodedFrag swapF (fun _ => LabelCode.swapCode))).seq Q).seq (DeferredFrag.ofCodedFrag swapF (fun _ => LabelCode.swapCode))).seq (DeferredFrag.ofCodedFrag consF (fun _ => LabelCode.consCode)))
    (t := fun n => (3 * n + 3) + t n + (2 * (u n + n) + 4) + s n +
      (2 * (v n + u n) + 4) + (2 * (u n + v n) + 6))
    (s := fun n => u n + v n + 2)
    ((((((pb_lin 3 3 PBWitness.id').add ht).add (pb_lin 2 4 (hu.add PBWitness.id'))).add hs).add
      (pb_lin 2 4 (hv.add hu))).add (pb_lin 2 6 (hu.add hv)))
    ((hu.add hv).add (PBWitness.const 2)) (fun x M A B N => ?_) fun x => ?_
  · simp only [P,Q,DeferredFrag.force_seq, DeferredFrag.force_ofCodedFrag]
    have h := (((((dupW M A B N x).seq (hf.runsSeparate x (wd x ++ M) A B N)).seq
      (swapW M A B N (f x) x)).seq (hg.runsSeparate x (wd (f x) ++ M) A B N)).seq
      (swapW M A B N (g x) (f x))).seq (consW M A B N (f x) (g x))
    refine h.mono ?_
    have h1 := hf.lengthSeparate x
    have h2 := hg.lengthSeparate x
    change len (f x) ≤ u (len x) at h1
    change len (g x) ≤ v (len x) at h2
    change (3*len x+3)+t (len x)+(2*(len (f x)+len x)+4)+s (len x)+
      (2*(len (g x)+len (f x))+4)+(2*(len (f x)+len (g x))+6) ≤
      (3*len x+3)+t (len x)+(2*(u (len x)+len x)+4)+s (len x)+
      (2*(v (len x)+u (len x))+4)+(2*(u (len x)+v (len x))+6)
    omega
  · have h1 := hf.lengthSeparate x
    have h2 := hg.lengthSeparate x
    change len (f x) ≤ u (len x) at h1
    change len (g x) ≤ v (len x) at h2
    rw [len_pair]
    omega

/-- Compile a let-binding: compute f once, retain the input and consume the
result through a context/value pair. In contrast, using hf at each syntactic
occurrence of f duplicates the machine computation. -/
def letIn {f : α → β} {k : α → β → γ}
    (hf : PolyTWitness f) (hk : PolyTWitness (fun p : α × β => k p.1 p.2)) :
    PolyTWitness (fun x => k x (f x)) :=
  comp hk (prodMk id' hf)

private def fst0 : PolyTWitness (fun p : β × γ => p.1) := by
  refine PolyTWitness.ofCoded ((unconsF.seq swapF).seq dropF)
    (fun _ => LabelCode.sum (LabelCode.sum LabelCode.unconsCode LabelCode.swapCode) LabelCode.move) (t := fun n => (2 * n + 6) + (2 * n + 4) + (n + 1)) (s := fun n => n)
    (((pb_lin 2 6 PBWitness.id').add (pb_lin 2 4 PBWitness.id')).add (PBWitness.id'.add (PBWitness.const 1))) PBWitness.id' ?_ ?_
  · rintro ⟨a, b⟩ M A B N
    have h := ((unconsW M A B N a b).seq (swapW M A B N a b)).seq (dropW (wd a ++ M) A B N b)
    refine h.mono ?_
    have h1 := len_pair a b
    omega
  · rintro ⟨a, b⟩
    have h1 := len_pair a b
    change len a ≤ len (a, b)
    omega

private def snd0 : PolyTWitness (fun p : β × γ => p.2) := by
  refine PolyTWitness.ofCoded (unconsF.seq dropF)
    (fun _ => LabelCode.sum LabelCode.unconsCode LabelCode.move) (t := fun n => (2 * n + 6) + (n + 1)) (s := fun n => n)
    ((pb_lin 2 6 PBWitness.id').add (PBWitness.id'.add (PBWitness.const 1))) PBWitness.id' ?_ ?_
  · rintro ⟨a, b⟩ M A B N
    have h := (unconsW M A B N a b).seq (dropW (wd b ++ M) A B N a)
    refine h.mono ?_
    have h1 := len_pair a b
    omega
  · rintro ⟨a, b⟩
    have h1 := len_pair a b
    change len b ≤ len (a, b)
    omega

def fst {f : α → β × γ} (hf : PolyTWitness f) : PolyTWitness (fun x => (f x).1) :=
  comp fst0 hf
def snd {f : α → β × γ} (hf : PolyTWitness f) : PolyTWitness (fun x => (f x).2) :=
  comp snd0 hf

/-! Constructors. Each of them is written as a pair. -/
def some' {f : α → β} (hf : PolyTWitness f) : PolyTWitness (fun x => some (f x)) :=
  of_wd (prodMk hf (const ())) id (fun _ => rfl) fun _ => rfl
def inl' {f : α → β} (hf : PolyTWitness f) : PolyTWitness (fun x => (Sum.inl (f x) : β ⊕ γ)) :=
  of_wd (prodMk (const false) hf) id (fun _ => rfl) fun _ => rfl
def inr' {f : α → γ} (hf : PolyTWitness f) : PolyTWitness (fun x => (Sum.inr (f x) : β ⊕ γ)) :=
  of_wd (prodMk (const true) hf) id (fun _ => rfl) fun _ => rfl
def cons' {f : α → β} {l : α → List β} (hf : PolyTWitness f) (hl : PolyTWitness l) : PolyTWitness (fun x => f x :: l x) :=
  of_wd (prodMk hf hl) id (fun _ => rfl) fun _ => rfl

end Groundwork.PolyTWitness
