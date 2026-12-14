import GIR.Complexity.Composition.PolyTScheduledDimensions
import GIR.Complexity.Geography.PolyTPreparationResources
import GIR.Complexity.Composition.PolyTConcreteLeaf
import GIR.Complexity.Representation.EncodedSize
import GIR.Complexity.Asymptotics.PolynomialEnvelope

/-! Turn the actual scheduled numerical allowances into a single fixed
polynomial times a sublinear exponential. The materialized preparation
and radix-list sizes are charged using their certified producers. -/
namespace GIR.Complexity.PolyTDenseTraversal
open Groundwork GIR.Geography GIR.Counting GIR.RobustRetrieval
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem physical_mono {q : PreparedOutput} {A B : Nat} (h : PhysicalDimensions q A) (hAB : A ≤ B) : PhysicalDimensions q B := by
  refine ⟨h.1.trans hAB,?_⟩
  intro i hi
  refine ⟨(h.2 i hi).1.trans hAB,?_⟩
  intro j hj
  exact ⟨((h.2 i hi).2 j hj).1.trans hAB,((h.2 i hi).2 j hj).2.trans hAB⟩

/-- Preparation and geographic enumeration are independent factors in the
physical dimension allowance. Only the key exponent is scaled by the
polynomial degree of the prepared representation and its radix list. -/
abbrev dimensionExponentAt (C m n s : Nat) : Nat :=
  m*PolyTHintKeys.keyExponentAt s + 4*structuralExponentAt C n s

def dimensionExponent (C m n : Nat) : Nat :=
  dimensionExponentAt C m n (scheduleScale n)

theorem dimensionExponent_sublinear (C m : Nat) : SublinearExponent (dimensionExponent C m) :=
  sublinearExponent_add (sublinearExponent_mul m PolyTHintKeys.keyExponent_sublinear)
    (sublinearExponent_mul 4 (structuralExponent_sublinear C))

/-- The separated exponent is no greater than scaling both terms together. -/
theorem dimensionExponent_le_common (C m n : Nat) (hm : 1 ≤ m) :
    dimensionExponent C m n ≤
      m*(PolyTHintKeys.keyExponent n + 4*structuralExponent C n) := by
  unfold dimensionExponent
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _

/-- Compose the preparation and radix output bounds with independent
coefficients and degrees. No common PB coefficient becomes an exponent. -/
def dimensionBudget (w : PolyTPreparationRun.PreparationBudget)
    (r : EncodedSize.SizeBound radices) (n : Nat) : Nat :=
  w.polynomial.scale*(n+1)^w.polynomial.degree +
    r.bound (w.polynomial.scale*(n+1)^w.polynomial.degree)+7

def dimensionBudgetPolynomial (w : PolyTPreparationRun.PreparationBudget)
    (r : EncodedSize.SizeBound radices) : PBWitness (dimensionBudget w r) := by
  let Q := resourceMonomial_witness w.polynomial.parameters
  exact (Q.add (r.polynomial.comp Q)).add (PBWitness.const 7)

theorem scheduled_dimensions_subexponential_profile_of (C : Nat)
    (w : PolyTPreparationRun.PreparationBudget) (r : EncodedSize.SizeBound radices) :
    UniformSubexponentialResourcesWith
      (fun H => H = dimensionExponent C (dimensionBudgetPolynomial w r).degree) fun bound =>
      ∀ x : PolyTPreparationRun.Input,
        PolyTPreparationRun.reducedVariableCount x ≤
          C * (scheduleScale (PolyTPreparationRun.originalVariableCount x))^4 *
            PolyTPreparationRun.originalVariableCount x →
        validGraph (PolyTPreparationRun.reducedVariableCount x)
          ((PolyTPreparationRun.reducedFormula x).map (List.map Prod.fst)) = true →
        PhysicalDimensions (PolyTPreparationRun.expected x)
          (bound (PolyTPreparationRun.originalVariableCount x) (size x + 2)) := by
  let Q := fun n : Nat => w.polynomial.scale*(n+1)^w.polynomial.degree
  let R := dimensionBudget w r
  let P := dimensionBudgetPolynomial w r
  let d := P.degree
  let a := P.scale
  refine ⟨2*a,d,dimensionExponent C d,dimensionExponent_sublinear C d,rfl,?_⟩
  intro x hx hv
  let n := x.1.length
  let N := x.2.1.length
  let q := PolyTPreparationRun.expected x
  let k := PolyTHintKeys.keyExponent n
  let j := 4*structuralExponent C n
  let Z := size x+2^k
  have hsize : size q ≤ Q Z := by
    have h := (le_max_right (size (PolyTPreparationRun.parameters x)+2^(PolyTHintKeys.keyExponent n)+1) (size q+1))
    change size q+1 ≤ PolyTPreparationRun.budget x at h
    exact (Nat.le_succ _).trans (h.trans ((w.le x).trans (w.polynomial.le_separate _)))
  have hr := (r.le q).trans (r.monotone hsize)
  have hphys : PhysicalDimensions q ((size q+size (radices q)+7)*(2^(4*structuralExponent C n)+1)) := by
    exact scheduled_physical_dimensions C n N x.2.2 hx hv
  have hbound : size q+size (radices q)+7 ≤ R Z :=
    Nat.add_le_add_right (Nat.add_le_add hsize hr) 7
  have hRZ : R Z ≤ a*(size x+2)^d*2^(d*k) :=
    (P.le_separate Z).trans (polynomial_exponential_sum a d (size x) k)
  have hj : 2^j+1 ≤ 2*2^j := by
    have hp := Nat.two_pow_pos j
    omega
  apply physical_mono hphys
  calc
    _ ≤ (a*(size x+2)^d*2^(d*k))*(2*2^j) :=
      Nat.mul_le_mul (hbound.trans hRZ) hj
    _ = (2*a)*(size x+2)^d*2^(dimensionExponent C d n) := by
      change _ = (2*a)*(size x+2)^d*2^(d*k+j)
      rw [Nat.pow_add]
      ac_rfl

theorem scheduled_dimensions_subexponential_profile (C : Nat) :
    UniformSubexponentialResourcesWith
      (fun H => ∃ m : Nat, H = dimensionExponent C m) fun bound =>
      ∀ x : PolyTPreparationRun.Input,
        PolyTPreparationRun.reducedVariableCount x ≤
          C * (scheduleScale (PolyTPreparationRun.originalVariableCount x))^4 *
            PolyTPreparationRun.originalVariableCount x →
        validGraph (PolyTPreparationRun.reducedVariableCount x)
          ((PolyTPreparationRun.reducedFormula x).map (List.map Prod.fst)) = true →
        PhysicalDimensions (PolyTPreparationRun.expected x)
          (bound (PolyTPreparationRun.originalVariableCount x) (size x + 2)) := by
  obtain ⟨w⟩ := PolyTPreparationRun.preparationBudget_nonempty
  obtain ⟨r⟩ := EncodedSize.sizeBound_nonempty radices_poly
  obtain ⟨K,e,H,hH,hshape,hr⟩ := scheduled_dimensions_subexponential_profile_of C w r
  exact ⟨K,e,H,hH,⟨(dimensionBudgetPolynomial w r).degree,hshape⟩,hr⟩

theorem scheduled_dimensions_subexponential (C : Nat) :
    UniformSubexponentialResources fun bound =>
      ∀ x : PolyTPreparationRun.Input,
        PolyTPreparationRun.reducedVariableCount x ≤
          C * (scheduleScale (PolyTPreparationRun.originalVariableCount x))^4 *
            PolyTPreparationRun.originalVariableCount x →
        validGraph (PolyTPreparationRun.reducedVariableCount x)
          ((PolyTPreparationRun.reducedFormula x).map (List.map Prod.fst)) = true →
        PhysicalDimensions (PolyTPreparationRun.expected x)
          (bound (PolyTPreparationRun.originalVariableCount x) (size x + 2)) := by
  obtain ⟨K,e,H,hH,_,hr⟩ := scheduled_dimensions_subexponential_profile C
  exact ⟨K,e,H,hH,hr⟩

#print axioms dimensionExponent_sublinear
#print axioms dimensionExponent_le_common
#print axioms scheduled_dimensions_subexponential_profile
#print axioms scheduled_dimensions_subexponential
end GIR.Complexity.PolyTDenseTraversal
