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
abbrev ScheduledDimensionsWitness (C : Nat) :=
  UniformResourceWitness (fun bound =>
      ∀ x : PolyTPreparationRun.Input,
        PolyTPreparationRun.reducedVariableCount x ≤
          C * (scheduleScale (PolyTPreparationRun.originalVariableCount x))^4 *
            PolyTPreparationRun.originalVariableCount x →
        validGraph (PolyTPreparationRun.reducedVariableCount x)
          ((PolyTPreparationRun.reducedFormula x).map (List.map Prod.fst)) = true →
        PhysicalDimensions (PolyTPreparationRun.expected x)
          (bound (PolyTPreparationRun.originalVariableCount x) (size x + 2)))

abbrev dimensionExponentAt (C m n s : Nat) : Nat :=
  m*PolyTHintKeys.keyExponentAt s+4*structuralExponentAt C n s

def dimensionExponent (C m n : Nat) : Nat :=
  dimensionExponentAt C m n (scheduleScale n)

theorem dimensionExponent_sublinear (C m : Nat) :
    SublinearExponent (dimensionExponent C m) :=
  sublinearExponent_add (sublinearExponent_mul m PolyTHintKeys.keyExponent_sublinear)
    (sublinearExponent_mul 4 (structuralExponent_sublinear C))

def scheduledDimensionsWitness (C : Nat) {B P : Nat → Nat}
    (hB : PBWitness B)
    (hb : ∀ x : PolyTPreparationRun.Input, PolyTPreparationRun.budget x ≤
      B (size x + 2^(PolyTHintKeys.keyExponent x.1.length)))
    (hP : PBWitness P) (mP : Monotone P)
    (hp : ∀ q : PreparedOutput, size (radices q) ≤ P (size q)) :
    ScheduledDimensionsWitness C := by
  let Q := resourceMonomial hB.parameters
  let hQ := resourceMonomial_witness hB.parameters
  let R := fun n : Nat => Q n+P (Q n)+7
  let hR : PBWitness R := (hQ.add (hP.comp hQ)).add (PBWitness.const 7)
  let d := hR.degree
  let a := hR.scale
  refine ⟨2*a,d,dimensionExponent C d,dimensionExponent_sublinear C d,?_⟩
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
    exact (Nat.le_succ _).trans (h.trans ((hb x).trans (hB.le_separate _)))
  have hr := (hp q).trans (mP hsize)
  have hphys : PhysicalDimensions q ((size q+size (radices q)+7)*(2^(4*structuralExponent C n)+1)) := by
    exact scheduled_physical_dimensions C n N x.2.2 hx hv
  have hbound : size q+size (radices q)+7 ≤ R Z :=
    Nat.add_le_add_right (Nat.add_le_add hsize hr) 7
  have hRZ : R Z ≤ a*(size x+2)^d*2^(d*k) :=
    (hR.le_separate Z).trans (polynomial_exponential_sum a d (size x) k)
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
  obtain ⟨B,hB,hb⟩ := PolyTPreparationRun.preparationBudget_polynomial
  obtain ⟨c,hc⟩ := hB
  obtain ⟨P,hP,mP,hp⟩ := EncodedSize.poly_size_bound radices_poly
  obtain ⟨d,hd⟩ := hP
  exact (scheduledDimensionsWitness C (B := B) (P := P)
    ⟨fun _ => (c,c),hc⟩ hb ⟨fun _ => (d,d),hd⟩ mP hp).toUniform

#print axioms scheduled_dimensions_subexponential
end GIR.Complexity.PolyTDenseTraversal
