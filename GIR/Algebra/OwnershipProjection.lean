import GIR.Algebra.FixedPolynomial
import GIR.Algebra.OwnershipInterpretation

/-! Ownership projection into the existing fixed-width coefficient algebra.
The projection forgets later coordinates and saturates earlier coordinates;
it is not equality of the original full polynomials, nor an unrestricted
multiplicative homomorphism into ordinary polynomial multiplication. -/
namespace GIR.Algebra
open OwnershipQuotient (project project_idem project_index_lt decode_shape decode_index index)

/-- Retain the projected key of each occurrence, dropping rejected terms. -/
def projectKeys (c a : Nat) (p : Poly) : Poly :=
  p.filterMap fun (e,v) => (project c a e).map (fun k => (k,v))

theorem projectKeys_support (c a : Nat) (p : Poly) :
    ∀ t ∈ projectKeys c a p, project c a t.1 = some t.1 := by
  intro t ht
  obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp ht
  rcases u with ⟨e,v⟩
  cases h : project c a e with
  | none => simp [h] at hu
  | some k =>
    simp [h] at hu
    subst t
    exact project_idem c a e k h

theorem projectKeys_width (c a : Nat) (p : Poly) : WidthOK (a+1) (projectKeys c a p) := by
  intro t ht
  have hk := projectKeys_support c a p t ht
  have hi := project_index_lt c a t.1 t.1 hk
  have hs := (decode_shape c a (index c a t.1) hi).1
  rw [decode_index c a t.1 hk] at hs
  exact hs

/-- Projected observations are ordinary coefficient observations with the
weight pulled back along ownership projection. -/
theorem projectKeys_observe (c a : Nat) (w : Exponent → Int) (p : Poly) :
    observe w (projectKeys c a p) = observe (liftWeight c a w) p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,v⟩
    cases h : project c a e with
    | none => simpa [projectKeys, h, observe, liftWeight] using ih
    | some k =>
      simp only [projectKeys, List.filterMap_cons, h, Option.map_some]
      change v*w k + observe w (projectKeys c a p) =
        v*liftWeight c a w e + observe (liftWeight c a w) p
      rw [ih]
      simp [liftWeight,h]

theorem projectKeys_ownerEq (c a : Nat) (p : Poly) :
    OwnerEq c a (projectKeys c a p) p := by
  intro w
  rw [projectKeys_observe]
  apply observe_congr
  intro e
  cases h : project c a e with
  | none => simp [liftWeight,h]
  | some k => simp [liftWeight,h,project_idem c a e k h]

/-- Ownership projection is well-defined on the common coefficient quotient.
The result has width a+1, regardless of the original storage width. -/
def ownerProjection (c a : Nat) (x : CoefficientClass) : FixedPolynomial (a+1) :=
  Quotient.liftOn x
    (fun p => FixedPolynomial.ofPoly (projectKeys c a p) (projectKeys_width c a p))
    (fun p q h => (FixedPolynomial.ofPoly_eq_iff _ _ _ _).mpr (fun w => by
      rw [projectKeys_observe, projectKeys_observe]
      exact h (liftWeight c a w)))

@[simp] theorem ownerProjection_mk (c a : Nat) (p : Poly) :
    ownerProjection c a (coefficientClass p) =
      FixedPolynomial.ofPoly (projectKeys c a p) (projectKeys_width c a p) := rfl

/-- Equality of the projected fixed-width classes captures precisely the
existing ownership equivalence, not a stronger full-polynomial equality. -/
theorem ownerEq_iff_projection (c a : Nat) (p q : Poly) :
    OwnerEq c a p q ↔
      ownerProjection c a (coefficientClass p) = ownerProjection c a (coefficientClass q) := by
  rw [ownerProjection_mk, ownerProjection_mk, FixedPolynomial.ofPoly_eq_iff]
  constructor
  · intro h w
    simpa only [projectKeys_observe] using h w
  · intro h w
    simpa only [projectKeys_observe] using h w

#print axioms projectKeys_observe
#print axioms ownerProjection
#print axioms ownerEq_iff_projection

end GIR.Algebra
