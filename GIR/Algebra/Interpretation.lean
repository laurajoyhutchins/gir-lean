import GIR.Algebra.Evaluation

/-! Operations and relational interpretation for marked polynomials.
The interface describes executable operations, not a ring instance on raw lists.
A refinement supplies the laws actually needed by the construction. -/
namespace GIR.Algebra

structure MarkedAlgebra (A : Type) where
  zero : A
  constant : Nat → Int → A
  insert : Exponent → Int → A → A
  add : A → A → A
  neg : A → A
  mul : A → A → A

def sparseAlgebra : MarkedAlgebra Poly :=
  ⟨[], scalar, insertTerm, add, neg, mul⟩

def scalarAlgebra : MarkedAlgebra Int :=
  ⟨0, fun _ z => z, fun _ c a => c + a, Int.add, Int.neg, Int.mul⟩

/-- A relation rather than raw representation equality permits extensional
coefficient equivalence and representations with different normalization. -/
structure Interpretation (a : MarkedAlgebra A) (b : MarkedAlgebra B)
    (R : A → B → Prop) : Prop where
  zero : R a.zero b.zero
  constant : ∀ w z, R (a.constant w z) (b.constant w z)
  insert : ∀ e c p q, R p q → R (a.insert e c p) (b.insert e c q)
  add : ∀ p q p' q', R p q → R p' q' → R (a.add p p') (b.add q q')
  neg : ∀ p q, R p q → R (a.neg p) (b.neg q)
  mul : ∀ p q p' q', R p q → R p' q' → R (a.mul p p') (b.mul q q')

theorem fold_related (R : A → B → Prop) (f : A → X → A) (g : B → X → B)
    (step : ∀ a b x, R a b → R (f a x) (g b x))
    (xs : List X) (a : A) (b : B) (h : R a b) :
    R (xs.foldl f a) (xs.foldl g b) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    exact step a b x h

theorem fold_map_related (R : A → B → Prop)
    (f : A → A → A) (g : B → B → B)
    (step : ∀ a b c d, R a b → R c d → R (f a c) (g b d))
    (u : X → A) (v : X → B) (hu : ∀ x, R (u x) (v x))
    (xs : List X) (a : A) (b : B) (h : R a b) :
    R ((xs.map u).foldl f a) ((xs.map v).foldl g b) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    exact step a b (u x) (v x) h (hu x)

def MarkedAlgebra.product (a : MarkedAlgebra A) (w : Nat) (xs : List A) : A :=
  xs.foldl a.mul (a.constant w 1)

theorem product_map_related {a : MarkedAlgebra A} {b : MarkedAlgebra B}
    {R : A → B → Prop} (h : Interpretation a b R) (w : Nat)
    (xs : List X) (f : X → A) (g : X → B) (hf : ∀ x, R (f x) (g x)) :
    R (a.product w (xs.map f)) (b.product w (xs.map g)) :=
  fold_map_related R a.mul b.mul h.mul f g hf xs _ _ (h.constant w 1)

theorem product_append_map_related {a : MarkedAlgebra A} {b : MarkedAlgebra B}
    {R : A → B → Prop} (h : Interpretation a b R) (w : Nat)
    (xs : List X) (ys : List Y)
    (f : X → A) (g : X → B) (u : Y → A) (v : Y → B)
    (hf : ∀ x, R (f x) (g x)) (hu : ∀ y, R (u y) (v y)) :
    R (a.product w (xs.map f ++ ys.map u))
      (b.product w (xs.map g ++ ys.map v)) := by
  unfold MarkedAlgebra.product
  simp only [List.foldl_append]
  exact fold_map_related R a.mul b.mul h.mul u v hu ys _ _
    (fold_map_related R a.mul b.mul h.mul f g hf xs _ _ (h.constant w 1))

theorem neg_atOne (p : Poly) : atOne (neg p) = -atOne p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    change -c + atOne (neg p) = -(c + atOne p)
    rw [ih]
    omega

/-- All-ones evaluation is valid for every raw sparse list, including
duplicate keys. It is not by itself an owned-coefficient observation. -/
theorem sparse_scalar_interpretation :
    Interpretation sparseAlgebra scalarAlgebra (fun p z => atOne p = z) := by
  constructor
  · rfl
  · intro w z
    exact scalar_atOne w z
  · intro e c p q hp
    change atOne (insertTerm e c p) = c + q
    rw [insert_atOne, hp]
  · intro p q p' q' hp hp'
    change atOne (add p p') = q + q'
    rw [add_atOne, hp, hp']
  · intro p q hp
    change atOne (neg p) = -q
    rw [neg_atOne, hp]
  · intro p q p' q' hp hp'
    change atOne (mul p p') = q * q'
    rw [mul_atOne, hp, hp']

#print axioms fold_related
#print axioms product_append_map_related
#print axioms sparse_scalar_interpretation
end GIR.Algebra
