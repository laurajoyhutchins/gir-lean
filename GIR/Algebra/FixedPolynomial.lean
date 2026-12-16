import GIR.Algebra.DegreeBounds
import GIR.Algebra.Evaluation
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs

/-! Fixed-width semantic polynomial algebra. The runtime still uses the
existing sparse lists. Width is carried by the type, while equality remains
the existing coefficient quotient, including cancellation and duplicates. -/
namespace GIR.Algebra

/-- A raw polynomial whose stored exponents all have the declared width. -/
abbrev SizedPoly (u : Nat) := { p : Poly // WidthOK u p }

/-- The width-indexed part of the existing coefficient quotient.
Membership asks for a width-correct representative, not for every raw
representative to have the same storage shape. -/
abbrev FixedPolynomial (u : Nat) :=
  { q : CoefficientClass // ∃ p : Poly, WidthOK u p ∧ coefficientClass p = q }

namespace FixedPolynomial

variable {u : Nat}

def ofPoly (p : Poly) (h : WidthOK u p) : FixedPolynomial u :=
  ⟨coefficientClass p, ⟨p, h, rfl⟩⟩

def ofSized (p : SizedPoly u) : FixedPolynomial u := ofPoly p.val p.property

def forget (p : FixedPolynomial u) : CoefficientClass := p.val

theorem forget_injective : Function.Injective (forget (u := u)) :=
  fun _ _ h => Subtype.ext h

@[simp] theorem forget_ofPoly (p : Poly) (h : WidthOK u p) :
    forget (ofPoly p h) = coefficientClass p := rfl

theorem ofPoly_eq_iff (p q : Poly) (hp : WidthOK u p) (hq : WidthOK u q) :
    ofPoly p hp = ofPoly q hq ↔ PolyEq p q := by
  constructor
  · intro h
    exact (coefficientClass_eq_iff p q).mp (congrArg forget h)
  · intro h
    exact forget_injective ((coefficientClass_eq_iff p q).mpr h)

def constant (u : Nat) (z : Int) : FixedPolynomial u :=
  ofPoly (scalar u z) (width_scalar u z)

def multiply (p q : FixedPolynomial u) : FixedPolynomial u :=
  ⟨p.val * q.val, by
    obtain ⟨a, ha, ea⟩ := p.property
    obtain ⟨b, hb, eb⟩ := q.property
    exact ⟨mul a b, width_mul u a b ha hb, by rw [coefficientClass_mul, ea, eb]⟩⟩

def plus (p q : FixedPolynomial u) : FixedPolynomial u :=
  ⟨p.val + q.val, by
    obtain ⟨a, ha, ea⟩ := p.property
    obtain ⟨b, hb, eb⟩ := q.property
    exact ⟨add a b, width_add u a b ha hb, by rw [coefficientClass_add, ea, eb]⟩⟩

def opposite (p : FixedPolynomial u) : FixedPolynomial u :=
  ⟨-p.val, by
    obtain ⟨a, ha, ea⟩ := p.property
    exact ⟨neg a, width_neg u a ha, by rw [coefficientClass_neg, ea]⟩⟩

private theorem zip_zero (e : Exponent) (u : Nat) (h : e.length = u) :
    List.zipWith (·+·) (List.replicate u 0) e = e := by
  subst u
  induction e with
  | nil => rfl
  | cons a es ih => simp [List.replicate_succ, ih]

private theorem observe_on_support (p : Poly) (f g : Exponent → Int)
    (h : ∀ t ∈ p, f t.1 = g t.1) : observe f p = observe g p := by
  unfold observe
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨e,c⟩ := t
  change c * f e = c * g e
  rw [h (e,c) ht]

/-- The unit law is valid precisely on the fixed-width domain. -/
theorem raw_scalar_mul_observe (p : Poly) (hp : WidthOK u p)
    (z : Int) (w : Exponent → Int) :
    observe w (mul (scalar u z) p) = z * observe w p := by
  rw [observe_mul, observe_scalar]
  congr 1
  apply observe_on_support
  intro t ht
  rw [zip_zero t.1 u (hp t ht)]

theorem raw_one_mul (p : Poly) (hp : WidthOK u p) :
    PolyEq (mul (scalar u 1) p) p := by
  intro w
  rw [raw_scalar_mul_observe p hp, Int.one_mul]

theorem raw_negOne_mul (p : Poly) (hp : WidthOK u p) :
    PolyEq (mul (scalar u (-1)) p) (neg p) := by
  intro w
  rw [raw_scalar_mul_observe p hp, observe_neg, Int.neg_mul, Int.one_mul]

private theorem multiply_assoc (p q r : FixedPolynomial u) :
    multiply (multiply p q) r = multiply p (multiply q r) := by
  apply forget_injective
  change (p.val * q.val) * r.val = p.val * (q.val * r.val)
  ac_rfl

private theorem multiply_comm (p q : FixedPolynomial u) :
    multiply p q = multiply q p := by
  apply forget_injective
  change p.val * q.val = q.val * p.val
  ac_rfl

private theorem multiply_one_left (p : FixedPolynomial u) :
    multiply (constant u 1) p = p := by
  apply forget_injective
  obtain ⟨a, ha, he⟩ := p.property
  change coefficientClass (scalar u 1) * p.val = p.val
  rw [← he, ← coefficientClass_mul]
  exact (coefficientClass_eq_iff _ _).mpr (raw_one_mul a ha)

/-- Unlike the mixed-width quotient, each indexed algebra has a genuine
commutative multiplicative monoid. -/
instance : CommMonoid (FixedPolynomial u) where
  mul := multiply
  one := constant u 1
  mul_assoc := multiply_assoc
  one_mul := multiply_one_left
  mul_one p := (multiply_comm p (constant u 1)).trans (multiply_one_left p)
  mul_comm := multiply_comm

instance : Add (FixedPolynomial u) := ⟨plus⟩
instance : Neg (FixedPolynomial u) := ⟨opposite⟩
instance : Zero (FixedPolynomial u) := ⟨constant u 0⟩

@[simp] theorem forget_one : forget (1 : FixedPolynomial u) =
    coefficientClass (scalar u 1) := rfl

@[simp] theorem forget_mul (p q : FixedPolynomial u) :
    forget (p * q) = forget p * forget q := rfl

@[simp] theorem forget_add (p q : FixedPolynomial u) :
    forget (p + q) = forget p + forget q := rfl

@[simp] theorem forget_neg (p : FixedPolynomial u) :
    forget (-p) = -forget p := rfl

@[simp] theorem ofPoly_mul (p q : Poly) (hp : WidthOK u p) (hq : WidthOK u q) :
    ofPoly (mul p q) (width_mul u p q hp hq) = ofPoly p hp * ofPoly q hq := rfl

@[simp] theorem ofPoly_add (p q : Poly) (hp : WidthOK u p) (hq : WidthOK u q) :
    ofPoly (add p q) (width_add u p q hp hq) = ofPoly p hp + ofPoly q hq := rfl

@[simp] theorem ofPoly_neg (p : Poly) (hp : WidthOK u p) :
    ofPoly (neg p) (width_neg u p hp) = -ofPoly p hp := rfl

/-- Distributivity is inherited from the shared coefficient algebra. -/
theorem mul_add_law (p q r : FixedPolynomial u) : p * (q + r) = p * q + p * r :=
  forget_injective (coefficientClass_mul_add p.val q.val r.val)

/-- The all-ones evaluation is a genuine unital multiplicative map on
the fixed-width algebra. -/
def evaluateOne (p : FixedPolynomial u) : Int := classAtOne (forget p)

@[simp] theorem evaluateOne_ofPoly (p : Poly) (hp : WidthOK u p) :
    evaluateOne (ofPoly p hp) = atOne p := classAtOne_mk p

def evaluateOneHom (u : Nat) : FixedPolynomial u →* Int where
  toFun := evaluateOne
  map_one' := by
    change classAtOne (coefficientClass (scalar u 1)) = 1
    rw [classAtOne_mk, scalar_atOne]
  map_mul' p q := classAtOne_mul p.val q.val

theorem evaluateOne_add (p q : FixedPolynomial u) :
    evaluateOne (p + q) = evaluateOne p + evaluateOne q :=
  classAtOne_add p.val q.val

theorem evaluateOne_neg (p : FixedPolynomial u) :
    evaluateOne (-p) = -evaluateOne p := classAtOne_neg p.val

#print axioms raw_scalar_mul_observe
#print axioms raw_one_mul
#print axioms raw_negOne_mul
#print axioms forget_injective
#print axioms evaluateOneHom

end FixedPolynomial
end GIR.Algebra
