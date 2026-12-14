/-
Witness-preserving counterparts of ToTuring/Bound.lean and ToTuring/PolyT.lean.
Proofs adapted from Anthropic formal-math, Apache-2.0.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
import ToTuring.PolyT
import GIR.Complexity.Composition.DeferredFragment
import GIR.Complexity.Asymptotics.PolynomialEnvelope

/-! The computational fields of these structures are ordinary data. There is
intentionally no constructor from a bare PB or PolyT proof to a witness.
The existing propositions and the frozen acceptance theorem remain unchanged. -/
namespace Groundwork
open TM

/-- Independent coefficient and degree. Keep the numerical data delayed
so that obtaining a fragment does not normalize its resource bound. -/
structure PBWitness (t : Nat → Nat) where
  parameters : Unit → GIR.PolynomialEnvelope
  le_separate : ∀ n, t n ≤ (parameters ()).eval (n+1)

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

/-- Fixed powers preserve independent polynomial parameters. -/
def pow (ht : PBWitness t) (k : Nat) : PBWitness (fun n => t n ^ k) := by
  refine ⟨fun _ => (ht.scale^k,ht.degree*k),fun n => ?_⟩
  change t n ^ k ≤ ht.scale^k*(n+1)^(ht.degree*k)
  calc
    _ ≤ (ht.scale*(n+1)^ht.degree)^k := Nat.pow_le_pow_left (ht.le_separate n) k
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul]

def canonical (c : Unit → Nat) : PBWitness (fun n => c () * (n + 1) ^ c ()) :=
  ⟨fun _ => (c (),c ()), fun _ => le_rfl⟩

end PBWitness

/-- The monomial represented by delayed independent polynomial parameters. -/
def resourceMonomial (p : Unit → GIR.PolynomialEnvelope) (n : Nat) : Nat :=
  (p ()).eval (n+1)

theorem resourceMonomial_mono (p : Unit → GIR.PolynomialEnvelope) :
    Monotone (resourceMonomial p) :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

def resourceMonomial_witness (p : Unit → GIR.PolynomialEnvelope) : PBWitness (resourceMonomial p) :=
  ⟨p,fun _ => le_rfl⟩

/-- A fixed fragment with independent time and returned-length certificates.
Only conversion to propositional PolyT uses the old common exponent. -/
structure PolyTWitness {α β : Type} [Enc α] [Enc β] (f : α → β) where
  deferred : DeferredFrag (fun _ : Stk => Sym) (Option Sym)
  timeParameters : Unit → GIR.PolynomialEnvelope
  outputParameters : Unit → GIR.PolynomialEnvelope
  runsSeparate : ∀ (x : α) (M A B N : List Sym),
    deferred.force.Within (st (wd x ++ M) A B N) (resourceMonomial timeParameters (len x))
      (st (wd (f x) ++ M) A B N)
  lengthSeparate : ∀ x, len (f x) ≤ resourceMonomial outputParameters (len x)

namespace PolyTWitness
variable {α β : Type} [Enc α] [Enc β] {f : α → β}

def timeBound (w : PolyTWitness f) : Nat → Nat := resourceMonomial w.timeParameters
def outputBound (w : PolyTWitness f) : Nat → Nat := resourceMonomial w.outputParameters
def timePolynomial (w : PolyTWitness f) : PBWitness w.timeBound :=
  resourceMonomial_witness w.timeParameters
def outputPolynomial (w : PolyTWitness f) : PBWitness w.outputBound :=
  resourceMonomial_witness w.outputParameters

def commonParameters (w : PolyTWitness f) : Unit → GIR.PolynomialEnvelope :=
  fun _ => (max (w.timeParameters ()).1 (w.outputParameters ()).1,
    max (w.timeParameters ()).2 (w.outputParameters ()).2)

def exponent (w : PolyTWitness f) : Unit → Nat :=
  (resourceMonomial_witness w.commonParameters).coefficient

theorem time_le_common (w : PolyTWitness f) (n : Nat) :
    w.timeBound n ≤ resourceMonomial w.commonParameters n :=
  PB.bound_le (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem output_le_common (w : PolyTWitness f) (n : Nat) :
    w.outputBound n ≤ resourceMonomial w.commonParameters n :=
  PB.bound_le (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem runs (w : PolyTWitness f) (x : α) (M A B N : List Sym) :
    w.deferred.force.Within (st (wd x ++ M) A B N)
      (w.exponent ()*(len x+1)^w.exponent ()) (st (wd (f x) ++ M) A B N) :=
  (w.runsSeparate x M A B N).mono
    ((w.time_le_common _).trans ((resourceMonomial_witness w.commonParameters).le_bound _))

theorem lengthBound (w : PolyTWitness f) (x : α) :
    len (f x) ≤ w.exponent ()*(len x+1)^w.exponent () :=
  (w.lengthSeparate x).trans
    ((w.output_le_common _).trans ((resourceMonomial_witness w.commonParameters).le_bound _))

end PolyTWitness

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
    exact ⟨⟨DeferredFrag.ofFrag P, (fun _ => (c,c)), (fun _ => (c,c)), by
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
  timeParameters := ht.parameters
  outputParameters := hs.parameters
  runsSeparate x M A B N := (h x M A B N).mono (ht.le_separate _)
  lengthSeparate x := (hl x).trans (hs.le_separate _)

/-- Compatibility constructor for existing certified primitive fragments. -/
def of {f : α → β} (P : Fr) {t s : Nat → Nat}
    (ht : PBWitness t) (hs : PBWitness s)
    (h : ∀ (x : α) (M A B N : List Sym),
      P.Within (st (wd x ++ M) A B N) (t (len x)) (st (wd (f x) ++ M) A B N))
    (hl : ∀ x, len (f x) ≤ s (len x)) : PolyTWitness f :=
  ofDeferred (DeferredFrag.ofFrag P) ht hs (by simpa using h) hl

/-- Certified primitive with delayed, constructive label numbering. -/
def ofCoded {f : α → β} (P : Fr) (code : Unit → LabelCode P.Λ) {t s : Nat → Nat}
    (ht : PBWitness t) (hs : PBWitness s)
    (h : ∀ (x : α) (M A B N : List Sym),
      P.Within (st (wd x ++ M) A B N) (t (len x)) (st (wd (f x) ++ M) A B N))
    (hl : ∀ x, len (f x) ≤ s (len x)) : PolyTWitness f :=
  ofDeferred (DeferredFrag.ofCodedFrag P code) ht hs
    (by simpa only [DeferredFrag.force_ofCodedFrag] using h) hl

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
  ⟨w.deferred, resourceMonomial w.commonParameters,
    resourceMonomial_witness w.commonParameters, resourceMonomial_mono w.commonParameters,
    fun x M A B N => (w.runsSeparate x M A B N).mono (w.time_le_common _),
    fun x => (w.lengthSeparate x).trans (w.output_le_common _)⟩

def congr {f g : α → β} (w : PolyTWitness f) (e : ∀ x, f x = g x) : PolyTWitness g where
  deferred := w.deferred
  timeParameters := w.timeParameters
  outputParameters := w.outputParameters
  runsSeparate x M A B N := by rw [← e x]; exact w.runsSeparate x M A B N
  lengthSeparate x := by rw [← e x]; exact w.lengthSeparate x

def of_wd {α' β' : Type} [Enc α'] [Enc β'] {f : α → β}
    (hf : PolyTWitness f) {g : α' → β'} (φ : α' → α)
    (hφ : ∀ x, wd (φ x) = wd x) (hg : ∀ x, wd (g x) = wd (f (φ x))) :
    PolyTWitness g where
  deferred := hf.deferred
  timeParameters := hf.timeParameters
  outputParameters := hf.outputParameters
  runsSeparate x M A B N := by
    have h := hf.runsSeparate (φ x) M A B N
    simpa only [len, hφ, hg] using h
  lengthSeparate x := by
    have h := hf.lengthSeparate (φ x)
    simpa only [len, hφ, hg] using h

end PolyTWitness

/-- A single data-valued certificate for the three operations of a stepped
machine. The witness family selects the available compiler evidence. Each
operation uses exactly the state encoding certified by `carried`. -/
structure SteppedWitness
    (W : {α β : Type} → [Enc α] → [Enc β] → (α → β) → Type u)
    {α β : Type} [Enc α] [Enc β] (M : Stepped α β) where
  enc : Enc M.σ
  carried : @Carried M.σ enc M.sz
  init : @W α M.σ _ enc M.init
  step : @W M.σ M.σ enc enc M.step
  out : @W M.σ (Option β) enc _ M.out

namespace SteppedWitness

variable {W : {α β : Type} → [Enc α] → [Enc β] → (α → β) → Type u}
variable {V : {α β : Type} → [Enc α] → [Enc β] → (α → β) → Type v}
variable {α β : Type} [Enc α] [Enc β] {M : Stepped α β}

/-- Change the witness family without changing the machine, encoding or
carried-state guarantee. No witness is reconstructed from a proposition. -/
def map (w : SteppedWitness W M)
    (forget : ∀ {γ δ : Type} [Enc γ] [Enc δ] {f : γ → δ}, W f → V f) :
    SteppedWitness V M :=
  { enc := w.enc
    carried := w.carried
    init := @forget α M.σ _ w.enc M.init w.init
    step := @forget M.σ M.σ w.enc w.enc M.step w.step
    out := @forget M.σ (Option β) w.enc _ M.out w.out }

end SteppedWitness

/-- Data-valued counterpart of IsPolyT; no automatic instance search or
choice-based conversion from the propositional compiler is installed. -/
class IsPolyTWitness {α β : Type} [Enc α] [Enc β] (M : Stepped α β)
    extends SteppedWitness @PolyTWitness M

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
