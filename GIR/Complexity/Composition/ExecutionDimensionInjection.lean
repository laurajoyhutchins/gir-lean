import GIR.Complexity.Composition.ExecutionContractionInjection
import GIR.Complexity.Composition.PolyTPreparedDimensions

/-! Count the concrete contraction and traversal from physical dimensions.
No preparedCounter_polynomial_in_dimensions, contraction_polynomial_in_dimensions,
body_runs or aggregate run bound is used in these cardinality proofs. -/
namespace GIR.Complexity.ExecutionInjection
open Groundwork Stepped
open PolyTContractionRun PolyTDenseTraversal PolyTTraversal ProducerControl
open PolyTDensePair PolyTContractionTable GIR.Algebra.OwnershipQuotient

set_option maxHeartbeats 1000000 in
private theorem mapped_sum_le {α : Type} (xs : List α) (f : α → Nat)
    (B : Nat) (h : ∀ x ∈ xs, f x ≤ B) :
    (xs.map f).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Common capacity for the contraction, purely in terms of E. -/
set_option maxHeartbeats 1000000 in
def contractionCapacity (E : Nat) : Nat := 2*E+1+1+(E*(2*E+1)+1+1)

set_option maxHeartbeats 1000000 in
theorem concreteContraction_dimensionCode (p : PreparedOutput)
    (E : Nat) (h : PhysicalDimensions p E)
    (e g : List Nat) (i : Nat) (m : GIR.RobustRetrieval.Mask)
    (hi : i ∈ List.range (width p)) :
    TraceCode PolyTContractionRun.machine ((((p,e),i),g),m)
      (contractionCapacity E) := by
  let x : ContractInput := ((((p,e),i),g),m)
  let y : ColorInput := (x,allocationValue x)
  have hi' := List.mem_range.mp hi
  have hbase := h.1
  have hc := (h.2 i hi).1
  have hcolors : colors y = colorCount p := rfl
  have haxis : axis x = i := rfl
  have hcap : cap x = p.2 := rfl
  have hbound : colorAddressCount y ≤ E*(2*E+1) := by
    unfold colorAddressCount
    have hsum := mapped_sum_le (List.range (colors y))
      (fun j => 4*maskNodeCount (vars (y,j)).length (vars (y,j)).length+1)
      (2*E+1) (by
        intro j hj
        have hj' : j ∈ List.range (colorCount p) := by simpa [hcolors] using hj
        have hv := (h.2 i hi).2 j hj'
        have he : (vars (y,j)).length = clusterWidth p i j := rfl
        rw [he]
        omega)
    refine hsum.trans ?_
    simp only [List.length_range,hcolors]
    exact Nat.mul_le_mul_right _ (by omega)
  apply traceCode_mono (concreteContraction_traceCode x)
  unfold contractionAddressCount contractionCapacity
  change axis x+1+cells (cap x) (axis x)+1+(colorAddressCount y+1+1) ≤ _
  rw [haxis,hcap]
  omega

/-- Four product layers with independent address capacities, one
controller handoff each. This polynomial has fixed degree. -/
set_option maxHeartbeats 1000000 in
def denseCapacity (E : Nat) : Nat :=
  E*(E*(E*(E*(contractionCapacity E+1)+1)+1)+1)

set_option maxHeartbeats 1000000 in
theorem denseCapacity_poly : PB denseCapacity := by
  have hC : PB contractionCapacity := by
    unfold contractionCapacity
    exact (((((PB.const 2).mul PB.id').add (PB.const 1)).add (PB.const 1)).add
      (((PB.id'.mul (((PB.const 2).mul PB.id').add (PB.const 1))).add (PB.const 1)).add (PB.const 1)))
  unfold denseCapacity
  exact PB.id'.mul ((PB.id'.mul ((PB.id'.mul ((PB.id'.mul (hC.add (PB.const 1))).add (PB.const 1))).add (PB.const 1))).add (PB.const 1))

/-- Instantiation for the actual installed contraction, not an abstract
contraction callback. Every local domain is bounded by dimensions. -/
set_option maxHeartbeats 1000000 in
theorem concreteDense_dimensionCode (p : PreparedOutput)
    (E : Nat) (h : PhysicalDimensions p E) :
    TraceCode (body PolyTContractionRun.machine) p (denseCapacity E) := by
  have hcode := denseBody_traceCode PolyTContractionRun.machine p
    (contractionCapacity E)
    (fun e _ i hi g _ m _ => concreteContraction_dimensionCode p E h e g i m hi)
  apply traceCode_mono hcode
  have hbase := h.1
  have hA : 2*choiceNodes (radices p) ≤ E := by
    change _ + adviceVisits p + maskVisits p ≤ E at hbase
    unfold adviceVisits at hbase
    omega
  have hM : 2*maskNodeCount (incidences p) p.2 ≤ E := by
    unfold maskVisits at hbase
    omega
  have hw : width p ≤ E := by omega
  unfold traversalAddressCount denseCapacity
  dsimp only
  exact Nat.mul_le_mul hA (Nat.add_le_add_right
    (Nat.mul_le_mul hw (Nat.add_le_add_right
      (Nat.mul_le_mul hA (Nat.add_le_add_right
        (Nat.mul_le_mul hM (Nat.le_refl _)) 1)) 1)) 1)

#print axioms concreteContraction_dimensionCode
#print axioms denseCapacity_poly
#print axioms concreteDense_dimensionCode
end GIR.Complexity.ExecutionInjection
