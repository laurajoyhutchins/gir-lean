import Lean

/-! Ordered finite resource composition. The law is independent of the
machine model and of any particular interpretation of the resources. -/
namespace GIR

/-- A single relational finite traversal principle. The callback need only
preserve the relation on the actual list domain; occurrences are not deduplicated. -/
theorem foldl_related (R : A → B → Prop) (f : A → X → A) (g : B → X → B)
    (xs : List X) (p : A) (q : B) (h : R p q)
    (step : ∀ a b x, x ∈ xs → R a b → R (f a x) (g b x)) :
    R (xs.foldl f p) (xs.foldl g q) := by
  induction xs generalizing p q with
  | nil => exact h
  | cons x xs ih =>
    exact ih _ _ (step p q x (by simp) h)
      (fun a b y hy => step a b y (List.mem_cons_of_mem _ hy))

/-- Unary preservation is the relational fold with the second state ignored. -/
theorem foldl_preserves (Q : A → Prop) (step : A → X → A)
    (xs : List X) (acc : A) (ha : Q acc)
    (h : ∀ a x, x ∈ xs → Q a → Q (step a x)) :
    Q (xs.foldl step acc) :=
  foldl_related (fun a _ : A => Q a) step step xs acc acc ha
    (fun a _ x hx hp => h a x hx hp)

#print axioms foldl_related
#print axioms foldl_preserves

/-- A descending finite loop preserves an indexed relation. The equations
bind the proof to the actual executable loop, not a separately replayed list.
The invariant may reserve resources for the unprocessed indices. -/
theorem descending_preserves (loop : Nat → A → A) (step : Nat → A → A)
    (zero : ∀ a, loop 0 a = a)
    (succ : ∀ n a, loop (n+1) a = loop n (step n a))
    (P : Nat → A → Prop) (preserve : ∀ n a, P (n+1) a → P n (step n a))
    (n : Nat) (a : A) (h : P n a) : P 0 (loop n a) := by
  induction n generalizing a with
  | zero => simpa only [zero] using h
  | succ n ih =>
    rw [succ]
    exact ih _ (preserve n a h)

/-- Additive remaining-budget specialization; covers arbitrary initial
states and any descending prefix length, including zero. -/
theorem descending_mass_bound (loop : Nat → A → A) (step : Nat → A → A)
    (zero : ∀ a, loop 0 a = a)
    (succ : ∀ n a, loop (n+1) a = loop n (step n a))
    (mass : A → Nat) (budget : Nat → Nat) (hzero : budget 0 = 0)
    (hstep : ∀ n a, mass (step n a) + budget n ≤ mass a + budget (n+1))
    (n : Nat) (a : A) : mass (loop n a) ≤ mass a + budget n := by
  have h := descending_preserves loop step zero succ
    (fun j x => mass x + budget j ≤ mass a + budget n)
    (fun j x hx => Nat.le_trans (hstep j x) hx) n a (Nat.le_refl _)
  simpa only [hzero, Nat.add_zero] using h

#print axioms descending_preserves
#print axioms descending_mass_bound

structure ResourceAlgebra (R : Type) where
  unit : R
  combine : R → R → R
  assoc : ∀ x y z, combine (combine x y) z = combine x (combine y z)
  leftIdentity : ∀ x, combine unit x = x
  rightIdentity : ∀ x, combine x unit = x

namespace ResourceAlgebra

/-- Compose charges in traversal order, including repeated occurrences. -/
def total (a : ResourceAlgebra R) (charge : α → R) (xs : List α) : R :=
  xs.foldr (fun x r => a.combine (charge x) r) a.unit

/-- The state invariant is independent of the resource algebra. Each step
must certify its own charge; the theorem does not assert a physical cost model. -/
theorem foldl_preserves (a : ResourceAlgebra R) (xs : List α)
    (step : σ → α → σ) (charge : α → R) (inv : σ → R → Prop)
    (init : σ) (r : R) (hinit : inv init r)
    (hstep : ∀ x ∈ xs, ∀ s q, inv s q →
      inv (step s x) (a.combine q (charge x))) :
    inv (xs.foldl step init) (a.combine r (a.total charge xs)) := by
  induction xs generalizing init r with
  | nil => simpa [total, a.rightIdentity] using hinit
  | cons x xs ih =>
    have hx := hstep x (by simp) init r hinit
    have ht := ih (step init x) (a.combine r (charge x)) hx
      (fun y hy s q hs => hstep y (by simp [hy]) s q hs)
    simpa [total, a.assoc] using ht

def natAdd : ResourceAlgebra Nat where
  unit := 0
  combine := Nat.add
  assoc := Nat.add_assoc
  leftIdentity := Nat.zero_add
  rightIdentity := Nat.add_zero

/-- Signed accumulation is an exact additive resource interpretation. -/
def intAdd : ResourceAlgebra Int where
  unit := 0
  combine := Int.add
  assoc := Int.add_assoc
  leftIdentity := Int.zero_add
  rightIdentity := Int.add_zero

def natMul : ResourceAlgebra Nat where
  unit := 1
  combine := Nat.mul
  assoc := Nat.mul_assoc
  leftIdentity := Nat.one_mul
  rightIdentity := Nat.mul_one

def natMax : ResourceAlgebra Nat where
  unit := 0
  combine := max
  assoc := Nat.max_assoc
  leftIdentity := by intro n; exact Nat.zero_max n
  rightIdentity := by intro n; exact Nat.max_zero n

/-- Independent resources can have different composition laws. -/
def product (a : ResourceAlgebra R) (b : ResourceAlgebra S) :
    ResourceAlgebra (R × S) where
  unit := (a.unit, b.unit)
  combine := fun x y => (a.combine x.1 y.1, b.combine x.2 y.2)
  assoc := by intros; simp only [a.assoc, b.assoc]
  leftIdentity := by intro x; cases x; simp only [a.leftIdentity, b.leftIdentity]
  rightIdentity := by intro x; cases x; simp only [a.rightIdentity, b.rightIdentity]

theorem total_product (a : ResourceAlgebra R) (b : ResourceAlgebra S)
    (charge : α → R × S) (xs : List α) :
    (a.product b).total charge xs =
      (a.total (fun x => (charge x).1) xs, b.total (fun x => (charge x).2) xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (a.product b).combine (charge x) ((a.product b).total charge xs) =
      (a.combine (charge x).1 (a.total (fun y => (charge y).1) xs),
        b.combine (charge x).2 (b.total (fun y => (charge y).2) xs))
    rw [ih] <;> rfl

theorem total_natAdd (charge : α → Nat) (xs : List α) :
    natAdd.total charge xs = (xs.map charge).sum := by
  simp only [total,List.sum_eq_foldr,List.foldr_map]; rfl

theorem total_intAdd (charge : α → Int) (xs : List α) :
    intAdd.total charge xs = (xs.map charge).sum := by
  simp only [total,List.sum_eq_foldr,List.foldr_map]; rfl

/-- A uniform per-visit charge preserves the complete indexed invariant,
not only a scalar projection of the state. -/
theorem foldl_uniform_charge (xs : List α) (step : σ → α → σ)
    (inv : σ → Nat → Prop) (z : σ) (r C : Nat) (hz : inv z r)
    (h : ∀ x ∈ xs, ∀ s q, inv s q → inv (step s x) (q+C)) :
    inv (xs.foldl step z) (r + xs.length*C) := by
  have hf := natAdd.foldl_preserves xs step (fun _ => C) inv z r hz h
  change inv (xs.foldl step z) (r + natAdd.total (fun _ => C) xs) at hf
  simpa only [total_natAdd,List.map_const',List.sum_replicate_nat,Nat.mul_comm] using hf

#print axioms foldl_uniform_charge

/-- Exact readout of an ordered fold from its per-occurrence signed increment.
The state itself need not be a number or have an algebraic structure. -/
theorem foldl_observe_sum (xs : List α) (step : σ → α → σ)
    (charge : α → Int) (observe : σ → Int) (init : σ)
    (h : ∀ x ∈ xs, ∀ s, observe (step s x) = observe s + charge x) :
    observe (xs.foldl step init) = observe init + (xs.map charge).sum := by
  have he := intAdd.foldl_preserves xs step charge
    (fun s z => observe s = z) init (observe init) rfl
    (fun x hx s z hz => by
      change observe (step s x) = z + charge x
      rw [h x hx s, hz])
  change observe (xs.foldl step init) = observe init + intAdd.total charge xs at he
  simpa only [total_intAdd] using he

#print axioms foldl_observe_sum

theorem total_natMul (charge : α → Nat) (xs : List α) :
    natMul.total charge xs = (xs.map charge).prod := by
  simp only [total,List.prod_eq_foldr,List.foldr_map]; rfl

theorem total_natMax (charge : α → Nat) (xs : List α) :
    natMax.total charge xs = (xs.map charge).foldr max 0 := by
  simp only [total,List.foldr_map]; rfl

#print axioms foldl_preserves
#print axioms total_product
#print axioms total_natAdd
#print axioms total_natMax

/-- Additive weighted resource accounting for the actual ordered fold.
Each occurrence contributes its own bound. This is the callback-weight
principle recovered from #97, expressed through the shared algebra;
it makes no claim that an arbitrary charge is a physical bit cost. -/
theorem weighted_growth (xs : List α) (step : σ → α → σ)
    (charge : α → Nat) (cost : σ → Nat) (z : σ)
    (h : ∀ x ∈ xs, ∀ a, cost (step a x) ≤ cost a+charge x) :
    cost (xs.foldl step z) ≤ cost z+(xs.map charge).sum := by
  have hg := natAdd.foldl_preserves xs step charge
    (fun a q => cost a ≤ q) z (cost z) (Nat.le_refl _) (by
      intro x hx a q ha
      exact Nat.le_trans (h x hx a) (Nat.add_le_add_right ha (charge x)))
  change cost (xs.foldl step z) ≤ cost z+natAdd.total charge xs at hg
  rw [total_natAdd] at hg
  exact hg

theorem uniform_growth (xs : List α) (step : σ → α → σ)
    (cost : σ → Nat) (z : σ) (C : Nat)
    (h : ∀ x ∈ xs, ∀ a, cost (step a x) ≤ cost a+C) :
    cost (xs.foldl step z) ≤ cost z+xs.length*C := by
  exact foldl_uniform_charge xs step (fun a q => cost a ≤ q) z (cost z) C
    (Nat.le_refl _) (fun x hx a q ha => Nat.le_trans (h x hx a) (Nat.add_le_add_right ha C))

#print axioms weighted_growth
#print axioms uniform_growth

end ResourceAlgebra
end GIR

namespace GIR.ResourceAlgebra

/-- Generic finite list sum bound, including the empty list. -/
theorem sum_le_count_mul (xs : List α) (f : α → Nat) (C : Nat)
    (h : ∀ x ∈ xs, f x ≤ C) : (xs.map f).sum ≤ xs.length*C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

end GIR.ResourceAlgebra

namespace GIR

/-- Coefficient and degree are independent. The base is explicit so that
encoded length plus one and the uniform input base cannot be confused. -/
abbrev PolynomialEnvelope := Nat × Nat

namespace PolynomialEnvelope

def eval (p : PolynomialEnvelope) (base : Nat) : Nat :=
  p.1 * base ^ p.2

/-- A polynomial certificate expressed at its actual input base, with a
separate nonnegative binary exponent. Sublinearity belongs to the proof
about this exponent, not to the numerical representation. -/
def exponential (p : PolynomialEnvelope) (H : Nat → Nat)
    (n base : Nat) : Nat := p.eval base * 2^(H n)

@[simp] theorem eval_pair (K d base : Nat) :
    eval (K,d) base = K*base^d := rfl

@[simp] theorem exponential_pair (K d : Nat) (H : Nat → Nat) (n base : Nat) :
    exponential (K,d) H n base = K*base^d*2^(H n) := rfl

end PolynomialEnvelope
end GIR
