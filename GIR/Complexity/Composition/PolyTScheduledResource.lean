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

/-- The same preparation input that is consumed by the actual leaf gives
all physical dimensions required by the prepared counter. -/
def dimensionSeed (C n : Nat) : Nat :=
  PolyTHintKeys.keyExponent n + 4*structuralExponent C n

theorem dimensionSeed_sublinear (C : Nat) : SublinearExponent (dimensionSeed C) :=
  sublinearExponent_add PolyTHintKeys.keyExponent_sublinear
    (sublinearExponent_mul 4 (structuralExponent_sublinear C))

theorem scheduled_dimensions_subexponential_profile (C : Nat) :
    UniformSubexponentialResourcesWith
      (fun H => ∃ m : Nat, H = fun n => m*dimensionSeed C n) fun bound =>
      ∀ x : PolyTPreparationRun.Input,
        PolyTPreparationRun.reducedVariableCount x ≤
          C * (scheduleScale (PolyTPreparationRun.originalVariableCount x))^4 *
            PolyTPreparationRun.originalVariableCount x →
        validGraph (PolyTPreparationRun.reducedVariableCount x)
          ((PolyTPreparationRun.reducedFormula x).map (List.map Prod.fst)) = true →
        PhysicalDimensions (PolyTPreparationRun.expected x)
          (bound (PolyTPreparationRun.originalVariableCount x) (size x + 2)) := by
  obtain ⟨B,hB,hb⟩ := PolyTPreparationRun.preparationBudget_polynomial
  obtain ⟨c,hc⟩ := hB
  obtain ⟨P,hP,mP,hp⟩ := EncodedSize.poly_size_bound radices_poly
  let Q := fun n : Nat => c*(n+1)^c
  have hQ : PB Q := (PB.const c).mul ((PB.id'.add (PB.const 1)).pow c)
  have mQ : Monotone Q := fun a b hab => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) _)
  let R := fun n : Nat => (Q n+P (Q n)+7)*(n+1)
  have hR : PB R := ((hQ.add (hP.comp hQ)).add (PB.const 7)).mul (PB.id'.add (PB.const 1))
  obtain ⟨d,hd⟩ := hR
  let J := fun n => PolyTHintKeys.keyExponent n + 4*structuralExponent C n
  have hJ : SublinearExponent J := sublinearExponent_add PolyTHintKeys.keyExponent_sublinear (sublinearExponent_mul 4 (structuralExponent_sublinear C))
  refine ⟨d,d,fun n => d*J n,sublinearExponent_mul d hJ,⟨d,rfl⟩,?_⟩
  intro x hx hv
  let n := x.1.length
  let N := x.2.1.length
  let q := PolyTPreparationRun.expected x
  let Z := size x+2^(J n)
  have hkey : PolyTHintKeys.keyExponent n ≤ J n := Nat.le_add_right _ _
  have hstruct : 4*structuralExponent C n ≤ J n := Nat.le_add_left _ _
  have hZ : size x+2^(PolyTHintKeys.keyExponent n) ≤ Z := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hkey) _
  have hsize : size q ≤ Q Z := by
    have h := (le_max_right (size (PolyTPreparationRun.parameters x)+2^(PolyTHintKeys.keyExponent n)+1) (size q+1))
    change size q+1 ≤ PolyTPreparationRun.budget x at h
    exact (Nat.le_succ _).trans (h.trans ((hb x).trans ((hc _).trans (mQ hZ))))
  have hr := (hp q).trans (mP hsize)
  have hV : 2^(4*structuralExponent C n) ≤ Z := (Nat.pow_le_pow_right (by decide) hstruct).trans (Nat.le_add_left _ _)
  have hphys : PhysicalDimensions q ((size q+size (radices q)+7)*(2^(4*structuralExponent C n)+1)) := by
    exact scheduled_physical_dimensions C n N x.2.2 hx hv
  have hbound : (size q+size (radices q)+7)*(2^(4*structuralExponent C n)+1) ≤ R Z :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hsize hr) 7) (Nat.add_le_add_right hV 1)
  apply physical_mono hphys
  exact hbound.trans ((hd Z).trans (polynomial_exponential_sum d d (size x) (J n)))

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

#print axioms dimensionSeed_sublinear
#print axioms scheduled_dimensions_subexponential_profile
#print axioms scheduled_dimensions_subexponential
end GIR.Complexity.PolyTDenseTraversal
