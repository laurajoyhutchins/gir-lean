/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import GIR.Complexity.Composition.PolyTWitnessBasic
import ToTuring.Closure.Cases

/-! Witness-preserving branches using the existing certified machine heads. -/
namespace Groundwork.PolyTWitness
open TM Turing
variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

/-- Case distinction on a sum, without context. -/
def sumCore {f : β → δ} {g : γ → δ} (hf : PolyTWitness f) (hg : PolyTWitness g) : PolyTWitness (fun s : β ⊕ γ => s.elim f g) := by
  let P := hf.deferred
  let Q := hg.deferred
  let t := hf.timeBound
  let q := hg.timeBound
  let u := hf.outputBound
  let v := hg.outputBound
  let htp := hf.timePolynomial
  let hqp := hg.timePolynomial
  let htm := resourceMonomial_mono hf.timeParameters
  let hqm := resourceMonomial_mono hg.timeParameters
  let hP := hf.runsSeparate
  let hQ := hg.runsSeparate
  -- the tag true stands for inr, so g's fragment Q is the branch of the label true
  refine PolyTWitness.ofDeferred ((DeferredFrag.ofCodedFrag unconsF (fun _ => LabelCode.unconsCode)).seq (DeferredFrag.branch PolyT.tagHead Q P)) (t := fun n => (2 * n + 6) + (t n + q n + 1))
    (s := fun n => u n + v n) ?_ (hf.outputPolynomial.add hg.outputPolynomial) (fun x M A B N => ?_) (fun x => ?_)
  · exact (((PBWitness.const 2).mul PBWitness.id').add (PBWitness.const 6)).add ((htp.add hqp).add (PBWitness.const 1))
  · simp only [P,Q,DeferredFrag.force_seq, DeferredFrag.force_ofCodedFrag, DeferredFrag.force_branch]
    cases x with
    | inl y =>
      have hl : len (Sum.inl y : β ⊕ γ) = len y + 3 := by simp [len, wd, Enc.toV, TM.code]
      have c1 := unconsF_within (.bit false) (Enc.toV y) M A B N
      have c2 := PolyT.within_branch (P := Q.force) (Q := P.force) false (PolyT.tagHead_eq false (wd y ++ M) A B N) (hP y M A B N)
      refine (c1.seq c2).mono ?_
      have h1 : (TM.code (.bit false)).length = 1 := rfl
      have h2 : (TM.code (Enc.toV y)).length = len y := rfl
      have h3 : t (len y) ≤ t (len y + 3) := htm (by omega)
      simp only [hl, h1, h2]
      dsimp only [t, q, timeBound] at h3 ⊢
      omega
    | inr z =>
      have hl : len (Sum.inr z : β ⊕ γ) = len z + 3 := by simp [len, wd, Enc.toV, TM.code]
      have c1 := unconsF_within (.bit true) (Enc.toV z) M A B N
      have c2 := PolyT.within_branch (P := Q.force) (Q := P.force) true (PolyT.tagHead_eq true (wd z ++ M) A B N) (hQ z M A B N)
      refine (c1.seq c2).mono ?_
      have h1 : (TM.code (.bit true)).length = 1 := rfl
      have h2 : (TM.code (Enc.toV z)).length = len z := rfl
      have h3 : q (len z) ≤ q (len z + 3) := hqm (by omega)
      simp only [hl, h1, h2]
      dsimp only [t, q, timeBound] at h3 ⊢
      omega
  · cases x with
    | inl y =>
      have hl : len (Sum.inl y : β ⊕ γ) = len y + 3 := by simp [len, wd, Enc.toV, TM.code]
      have h3 : u (len y) ≤ u (len y + 3) := resourceMonomial_mono hf.outputParameters (by omega)
      have h4 : len (f y) ≤ u (len y) := hf.lengthSeparate y
      simp only [hl, Sum.elim_inl]
      omega
    | inr z =>
      have hl : len (Sum.inr z : β ⊕ γ) = len z + 3 := by simp [len, wd, Enc.toV, TM.code]
      have h3 : v (len z) ≤ v (len z + 3) := resourceMonomial_mono hg.outputParameters (by omega)
      have h4 : len (g z) ≤ v (len z) := hg.lengthSeparate z
      simp only [hl, Sum.elim_inr]
      omega

def listSplit_poly : PolyTWitness (PolyT.listSplit : List β → Unit ⊕ β × List β) := by
  refine PolyTWitness.ofCoded (Frag.branch PolyT.nilHead (PolyT.tagF true) (PolyT.tagF false))
    (fun _ => LabelCode.sum LabelCode.unit (LabelCode.sum
      (LabelCode.sum LabelCode.unit LabelCode.consCode) (LabelCode.sum LabelCode.unit LabelCode.consCode))) (t := fun n => 2 * n + 9 + 1) (s := fun n => n + 3)
    ?_ ?_ (fun l M A B N => ?_) (fun l => ?_)
  · exact (((PBWitness.const 2).mul PBWitness.id').add (PBWitness.const 9)).add (PBWitness.const 1)
  · exact PBWitness.id'.add (PBWitness.const 3)
  · cases l with
    | nil => exact PolyT.within_branch false (PolyT.nilHead_nil M A B N) (PolyT.tagF_within false .nil M A B N)
    | cons e r =>
      have h := PolyT.nilHead_cons (Enc.toV e) (wd r ++ [.R] ++ M) A B N
      have e0 : wd (e :: r) ++ M = .L :: (TM.code (Enc.toV e) ++ (wd r ++ [.R] ++ M)) := by
        simp [wd, Enc.toV, TM.code]
      have c := PolyT.tagF_within true (Enc.toV (e :: r)) M A B N
      rw [← e0] at h
      exact PolyT.within_branch true h c
  · cases l with
    | nil => simp [len, wd, Enc.toV, TM.code, PolyT.listSplit]
    | cons e r => simp [len, wd, Enc.toV, TM.code, PolyT.listSplit]; omega

/-! ### The case distinctions -/

/-- Case distinction on a Boolean c x; both branches see the context x. -/
def cond' {c : α → Bool} {f g : α → β} (hc : PolyTWitness c) (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => bif c x then f x else g x) := by
  let h1 : PolyTWitness (fun p : Bool × α => (bif p.1 then Sum.inr p.2 else Sum.inl p.2 : α ⊕ α)) :=
    of_wd (f := fun p : Bool × α => p) id' id (fun _ => rfl) (fun p => by rcases p with ⟨_ | _, x⟩ <;> rfl)
  exact (comp (sumCore hg hf) (comp h1 (prodMk hc id'))).congr (fun x => by dsimp only; cases c x <;> rfl)
/-- The same for `if … then … else` on a decidable proposition c x. -/
def ite' {c : α → Prop} [DecidablePred c] {f g : α → β} (hc : PolyTWitness fun x => decide (c x)) (hf : PolyTWitness f)
    (hg : PolyTWitness g) : PolyTWitness (fun x => if c x then f x else g x) :=
  (cond' hc hf hg).congr (fun x => by by_cases h : c x <;> simp [h])
/-- Case distinction on a sum s x; each branch sees the context x and what lies under the tag. -/
def sumElim {s : α → β ⊕ γ} {f : α → β → δ} {g : α → γ → δ} (hs : PolyTWitness s)
    (hf : PolyTWitness fun p : α × β => f p.1 p.2) (hg : PolyTWitness fun p : α × γ => g p.1 p.2) :
    PolyTWitness (fun x => (s x).elim (f x) (g x)) := by
  -- a sum is a pair of a bit and a tree; hand the context to what lies under the tag
  let _ : Enc V := ⟨id⟩
  let hd : PolyTWitness (fun p : (β ⊕ γ) × α =>
      (p.1.elim (fun y => Sum.inl (p.2, y)) (fun z => Sum.inr (p.2, z)) : α × β ⊕ α × γ)) :=
    of_wd (f := fun q : (Bool × V) × α => (q.1.1, (q.2, q.1.2))) (prodMk (fst (fst id')) (prodMk (snd id') (snd (fst id'))))
      (fun p => ((p.1.elim (fun _ => false) (fun _ => true), p.1.elim Enc.toV Enc.toV), p.2))
      (fun p => by rcases p with ⟨y | z, x⟩ <;> rfl) (fun p => by rcases p with ⟨y | z, x⟩ <;> rfl)
  exact (comp (sumCore hf hg) (comp hd (prodMk hs id'))).congr (fun x => by dsimp only; cases s x <;> rfl)
/-- Case distinction on a list l x: it is empty, or it has a first element and a rest; both branches
see the context x. -/
def listCases {l : α → List β} {d : α → γ} {f : α → β → List β → γ} (hl : PolyTWitness l) (hd : PolyTWitness d)
    (hf : PolyTWitness fun p : α × β × List β => f p.1 p.2.1 p.2.2) :
    PolyTWitness (fun x => match l x with | [] => d x | e :: r => f x e r) :=
  (sumElim (f := fun x _ => d x) (g := fun x q => f x q.1 q.2) (comp listSplit_poly hl) (comp hd (fst id')) hf).congr
    (fun x => by cases l x <;> rfl)
/-- Case distinction on an option o x; both branches see the context x. -/
def optionElim {o : α → Option β} {d : α → γ} {f : α → β → γ} (ho : PolyTWitness o) (hd : PolyTWitness d)
    (hf : PolyTWitness fun p : α × β => f p.1 p.2) : PolyTWitness (fun x => (o x).elim (d x) (f x)) := by
  -- an option has the tree of the list of its elements
  let h1 : PolyTWitness (fun x => (o x).toList) :=
    of_wd ho id (fun _ => rfl) (fun x => by show wd (o x).toList = wd (o x); cases o x <;> rfl)
  let h2 : PolyTWitness fun p : α × β × List β => f p.1 p.2.1 :=
    comp (g := fun p : α × β × List β => (p.1, p.2.1)) hf (prodMk (fst id') (fst (snd id')))
  exact (listCases (f := fun x e _ => f x e) h1 hd h2).congr (fun x => by cases o x <;> rfl)

end Groundwork.PolyTWitness

namespace Groundwork.IsPolyTWitness

open PolyTWitness
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

/-- Map a result through the existing typed output function; the state,
initialization and step instructions are unchanged. -/
@[instance_reducible] def mapOut {M : Stepped α β} (w : IsPolyTWitness M)
    {f : β → γ} (wf : PolyTWitness f) :
    IsPolyTWitness (M.mapOut f) := by
  letI : Enc M.σ := w.enc
  refine { enc := w.enc, carried := w.carried, init := w.init, step := w.step, out := ?_ }
  exact (optionElim w.out (const none) (some' (comp wf (snd id')))).congr
    (fun s => by change (M.out s).elim none (fun b => some (f b)) = (M.out s).map f; cases M.out s <;> rfl)


end Groundwork.IsPolyTWitness
