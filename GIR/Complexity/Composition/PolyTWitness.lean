/-
Witness-preserving counterparts of ToTuring/Bound.lean and ToTuring/PolyT.lean.
Proofs adapted from Anthropic formal-math, Apache-2.0.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
import ToTuring.PolyT
import GIR.Complexity.Composition.DeferredFragment

/-! The computational fields of these structures are ordinary data. There is
intentionally no constructor from a bare PB or PolyT proof to a witness.
The existing propositions and the frozen acceptance theorem remain unchanged. -/
namespace Groundwork
open TM

/-- Independent coefficient and degree. Keep the numerical data delayed
so that obtaining a fragment does not normalize its resource bound. -/
structure PBWitness (t : Nat → Nat) where
  parameters : Unit → Nat × Nat
  le_separate : ∀ n, t n ≤ (parameters ()).1 * (n+1) ^ (parameters ()).2

namespace PBWitness
variable {t s : Nat → Nat}

def scale (w : PBWitness t) : Nat := (w.parameters ()).1
def degree (w : PBWitness t) : Nat := (w.parameters ()).2

/-- Compatibility with the original one-number polynomial convention.
Only the boundary to PB needs this weakening. -/
def coefficient (w : PBWitness t) : Unit → Nat :=
  fun _ => max w.scale w.degree

theorem le_bound (w : PBWitness t) (n : Nat) :
    t n ≤ w.coefficient () * (n+1)^w.coefficient () :=
  (w.le_separate n).trans
    (PB.bound_le (Nat.le_max_left _ _) (Nat.le_max_right _ _))

theorem toPB (w : PBWitness t) : PB t := ⟨w.coefficient (), w.le_bound⟩

def const (a : Nat) : PBWitness (fun _ => a) :=
  ⟨fun _ => (a,0), fun _ => by simp⟩

def id' : PBWitness (fun n => n) :=
  ⟨fun _ => (1,1), fun n => by simp⟩

def add (ht : PBWitness t) (hs : PBWitness s) : PBWitness (fun n => t n + s n) := by
  refine ⟨fun _ => (ht.scale+hs.scale,max ht.degree hs.degree), fun n => ?_⟩
  change t n+s n ≤ (ht.scale+hs.scale)*(n+1)^max ht.degree hs.degree
  rw [Nat.add_mul]
  exact Nat.add_le_add ((ht.le_separate n).trans (PB.bound_le le_rfl (Nat.le_max_left _ _)))
    ((hs.le_separate n).trans (PB.bound_le le_rfl (Nat.le_max_right _ _)))

def mul (ht : PBWitness t) (hs : PBWitness s) : PBWitness (fun n => t n * s n) := by
  refine ⟨fun _ => (ht.scale*hs.scale,ht.degree+hs.degree), fun n => ?_⟩
  change t n*s n ≤ ht.scale*hs.scale*(n+1)^(ht.degree+hs.degree)
  calc
    _ ≤ (ht.scale*(n+1)^ht.degree)*(hs.scale*(n+1)^hs.degree) :=
      Nat.mul_le_mul (ht.le_separate n) (hs.le_separate n)
    _ = _ := by rw [Nat.pow_add]; ac_rfl

def comp (ht : PBWitness t) (hs : PBWitness s) : PBWitness (fun n => t (s n)) := by
  refine ⟨fun _ => (ht.scale*(hs.scale+1)^ht.degree,hs.degree*ht.degree), fun n => ?_⟩
  change t (s n) ≤ ht.scale*(hs.scale+1)^ht.degree*(n+1)^(hs.degree*ht.degree)
  have hp : 1 ≤ (n+1)^hs.degree := Nat.one_le_pow _ _ (by omega)
  have hbase : s n+1 ≤ (hs.scale+1)*(n+1)^hs.degree := by
    rw [Nat.add_mul,Nat.one_mul]
    have h := hs.le_separate n
    change s n ≤ hs.scale*(n+1)^hs.degree at h
    omega
  calc
    _ ≤ ht.scale*(s n+1)^ht.degree := ht.le_separate _
    _ ≤ ht.scale*((hs.scale+1)*(n+1)^hs.degree)^ht.degree :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc]

def canonical (c : Unit → Nat) : PBWitness (fun n => c () * (n + 1) ^ c ()) :=
  ⟨fun _ => (c (),c ()), fun _ => le_rfl⟩

end PBWitness

/-- A fixed fragment and a fixed bound, with the original PolyT frame and
output-length guarantees. Unlike PolyT, this structure lives in Type. -/
structure PolyTWitness {α β : Type} [Enc α] [Enc β] (f : α → β) where
  deferred : DeferredFrag (fun _ : Stk => Sym) (Option Sym)
  exponent : Unit → Nat
  runs : ∀ (x : α) (M A B N : List Sym),
    deferred.force.Within (st (wd x ++ M) A B N) (exponent () * (len x + 1) ^ exponent ())
      (st (wd (f x) ++ M) A B N)
  lengthBound : ∀ x, len (f x) ≤ exponent () * (len x + 1) ^ exponent ()

/-- Materialize the original certified fragment only at an explicit boundary. -/
def PolyTWitness.fragment {α β : Type} [Enc α] [Enc β] {f : α → β}
    (w : PolyTWitness f) : Fr := w.deferred.force

/-- A witness can be consumed by the existing polynomial-time proof API. -/
theorem PolyTWitness.toPolyT {α β : Type} [Enc α] [Enc β] {f : α → β}
    (w : PolyTWitness f) : PolyT f :=
  ⟨w.fragment, w.exponent (), w.runs, w.lengthBound⟩

/-- Logical equivalence only; this does not extract data from a proof. -/
theorem polyT_iff_nonempty_witness {α β : Type} [Enc α] [Enc β] (f : α → β) :
    PolyT f ↔ Nonempty (PolyTWitness f) := by
  constructor
  · rintro ⟨P, c, hr, hl⟩
    exact ⟨⟨DeferredFrag.ofFrag P, fun _ => c, by
      intro x M A B N
      rw [DeferredFrag.force_ofFrag]
      exact hr x M A B N, hl⟩⟩
  · rintro ⟨w⟩
    exact w.toPolyT

namespace PolyTWitness
variable {α β : Type} [Enc α] [Enc β]

def ofDeferred {f : α → β} (P : DeferredFrag (fun _ : Stk => Sym) (Option Sym)) {t s : Nat → Nat}
    (ht : PBWitness t) (hs : PBWitness s)
    (h : ∀ (x : α) (M A B N : List Sym),
      P.force.Within (st (wd x ++ M) A B N) (t (len x)) (st (wd (f x) ++ M) A B N))
    (hl : ∀ x, len (f x) ≤ s (len x)) : PolyTWitness f where
  deferred := P
  exponent := fun _ => max (ht.coefficient ()) (hs.coefficient ())
  runs x M A B N :=
    (h x M A B N).mono ((ht.le_bound _).trans
      (PB.bound_le (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  lengthBound x := ((hl x).trans (hs.le_bound _)).trans
    (PB.bound_le (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Compatibility constructor for existing certified primitive fragments. -/
def of {f : α → β} (P : Fr) {t s : Nat → Nat}
    (ht : PBWitness t) (hs : PBWitness s)
    (h : ∀ (x : α) (M A B N : List Sym),
      P.Within (st (wd x ++ M) A B N) (t (len x)) (st (wd (f x) ++ M) A B N))
    (hl : ∀ x, len (f x) ≤ s (len x)) : PolyTWitness f :=
  ofDeferred (DeferredFrag.ofFrag P) ht hs (by simpa using h) hl

/-- A data-valued view matching the existing PolyT.elim proof interface.
Both the fragment and the polynomial witness remain computational data. -/
structure Bounds (f : α → β) where
  deferred : DeferredFrag (fun _ : Stk => Sym) (Option Sym)
  time : Nat → Nat
  polynomial : PBWitness time
  monotone : Monotone time
  runs : ∀ (x : α) (M A B N : List Sym),
    deferred.force.Within (st (wd x ++ M) A B N) (time (len x)) (st (wd (f x) ++ M) A B N)
  lengthBound : ∀ x, len (f x) ≤ time (len x)

def elim {f : α → β} (w : PolyTWitness f) : Bounds f :=
  ⟨w.deferred, fun n => w.exponent () * (n + 1) ^ w.exponent (),
    PBWitness.canonical w.exponent, (PB.mono_bound (w.exponent ())).2, w.runs, w.lengthBound⟩

def congr {f g : α → β} (w : PolyTWitness f) (e : ∀ x, f x = g x) : PolyTWitness g where
  deferred := w.deferred
  exponent := w.exponent
  runs x M A B N := by rw [← e x]; exact w.runs x M A B N
  lengthBound x := by rw [← e x]; exact w.lengthBound x

def of_wd {α' β' : Type} [Enc α'] [Enc β'] {f : α → β}
    (hf : PolyTWitness f) {g : α' → β'} (φ : α' → α)
    (hφ : ∀ x, wd (φ x) = wd x) (hg : ∀ x, wd (g x) = wd (f (φ x))) :
    PolyTWitness g where
  deferred := hf.deferred
  exponent := hf.exponent
  runs x M A B N := by
    have h := hf.runs (φ x) M A B N
    simpa only [len, hφ, hg] using h
  lengthBound x := by
    have h := hf.lengthBound (φ x)
    simpa only [len, hφ, hg] using h

end PolyTWitness

/-- Data-valued counterpart of IsPolyT; no automatic instance search or
choice-based conversion from the propositional compiler is installed. -/
class IsPolyTWitness {α β : Type} [Enc α] [Enc β] (M : Stepped α β) where
  [enc : Enc M.σ]
  [carried : Carried M.σ]
  init : PolyTWitness M.init
  step : PolyTWitness M.step
  out : PolyTWitness M.out

@[instance_reducible] def IsPolyTWitness.toIsPolyT {α β : Type} [Enc α] [Enc β] {M : Stepped α β}
    (w : IsPolyTWitness M) : IsPolyT M := by
  letI : Enc M.σ := w.enc
  letI : Carried M.σ := w.carried
  exact {
    enc := w.enc
    carried := w.carried
    init := w.init.toPolyT
    step := w.step.toPolyT
    out := w.out.toPolyT }

end Groundwork
