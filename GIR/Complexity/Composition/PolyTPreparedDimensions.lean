import GIR.Complexity.Composition.PolyTPreparedCounterBound

/-! Reduce the prepared counter's resource premises to the numerical
quantities bounded by the coupled geographic schedule. -/
namespace GIR.Complexity.PolyTDenseTraversal
open Groundwork Groundwork.Stepped GIR.RobustRetrieval GIR.Counting GIR.Algebra.OwnershipQuotient
open PolyTContractionRun PolyTContractionTable PolyTTraversal ProducerControl
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def colorCount (p : PreparedOutput) : Nat := p.1.1.1

/-- The actual cluster variable-list length does not depend on advice,
selection, or coefficient allocation. The empty placeholders are only
used to express this numerical observation in the theorem. -/
def clusterWidth (p : PreparedOutput) (i j : Nat) : Nat :=
  (vars (allocated ((((p,[]),i),[]),[]),j)).length

def PhysicalDimensions (p : PreparedOutput) (E : Nat) : Prop :=
  size p + size (radices p) + width p + incidences p + p.2 + colorCount p +
    adviceVisits p + maskVisits p ≤ E ∧
  ∀ i ∈ List.range (width p), cells p.2 i ≤ E ∧
    ∀ j ∈ List.range (colorCount p), clusterWidth p i j ≤ E ∧
      2*maskNodeCount (clusterWidth p i j) (clusterWidth p i j) ≤ E

private theorem size_nat_value (n : Nat) : size n ≤ n+1 := by
  rw [size_nat]
  exact Nat.add_le_add_right (Nat.size_le.2 Nat.lt_two_pow_self) _
private theorem mask_size (m : Mask) : size m = 2*m.length+1 := by
  induction m with
  | nil => rfl
  | cons b bs ih => rw [size_cons,ih,size_bool,List.length_cons]; omega

private theorem allocation_result_size {s : alloc.σ} {b : Buffers} {T S : Nat}
    (h : alloc.Reaches S b s T) : size b ≤ S := by
  induction h with
  | @halt s t ho hs =>
    rcases s with w | ⟨n,ws,z⟩
    · change (none : Option Buffers) = some b at ho
      contradiction
    · change (if n=0 then some (ws,z) else none) = some b at ho
      by_cases hn : n=0
      · rw [ite_eq_left hn] at ho
        have he := Option.some.inj ho
        rw [← he]
        change size n+(size ws+size z)+1 ≤ S at hs
        change size ws+size z ≤ S
        omega
      · rw [ite_eq_right hn] at ho
        contradiction
  | step _ _ _ ih => exact ih

private def envelope (E : Nat) := (E+5)*(E+3)+40*E+100
private theorem envelope_pb : PB envelope :=
  ((((PB.id'.add (PB.const 5)).mul (PB.id'.add (PB.const 3))).add ((PB.const 40).mul PB.id')).add (PB.const 100))

/-- All remaining dimension bounds for the concrete traversal follow
from a common physical size/visit envelope. No assumption about a
coefficient value, transition cost, or execution witness appears here. -/
theorem traversalDimensions_of_physical (p : PreparedOutput) (E : Nat)
    (h : PhysicalDimensions p E) : TraversalDimensions p (envelope E) := by
  obtain ⟨hbase,haxis⟩ := h
  have hwidth := size_nat_value (width p)
  have hcap := size_nat_value p.2
  have hinc := size_nat_value (incidences p)
  have hm0 : size ((incidences p,p.2,[],true,true) : MaskControl) = size (incidences p)+size p.2+3 := by
    change size (incidences p)+(size p.2+(1+(1+1))) = _; omega
  have hc0 : size ((radices p,[],[],true,true) : ChoiceControl) = size (radices p)+4 := by
    change size (radices p)+(1+(1+(1+1))) = _; omega
  constructor
  · rw [hm0,hc0]
    unfold contextBudget envelope
    omega
  · intro e he i hi g hg m hm
    let x : ContractInput := ((((p,e),i),g),m)
    have hE := choices_size (radices p) e he
    have hG := choices_size (radices p) g hg
    have hi' := List.mem_range.mp hi
    have hiSize := size_nat_value i
    have hmL := ((boundedWeightMasks_mem_iff (incidences p) p.2 m).mp hm).1
    have hmSize := mask_size m
    rw [hmL] at hmSize
    have hx : size x ≤ 6*E+2 := by
      change size p + size e + size i + size g + size m ≤ 6*E+2
      omega
    have hD := (haxis i hi).1
    have ha : allocationBudget p.2 i ≤ (E+5)*(E+3)+E+5 := by
      have h1 := allocationBudget_le p.2 i
      have hm := Nat.mul_le_mul (show i+5 ≤ E+5 by omega) (show cells p.2 i+3 ≤ E+3 by omega)
      omega
    have ho := allocation_result_size (alloc_runs_bounded x)
    change size (allocated x).2 ≤ allocationBudget p.2 i at ho
    have hy : size (allocated x) ≤ (E+5)*(E+3)+7*E+7 := by
      change size x+size (allocated x).2 ≤ _
      omega
    change DimensionBound x (envelope E)
    refine ⟨hx.trans (by unfold envelope; omega),hy.trans (by unfold envelope; omega),?_,?_,?_,?_⟩
    · change i+1+cells p.2 i ≤ envelope E
      unfold envelope; omega
    · change allocationBudget p.2 i ≤ envelope E
      unfold envelope; omega
    · change colorCount p ≤ envelope E
      unfold envelope; omega
    · intro j hj
      let y : ClusterInput := (allocated x,j)
      have hj' : j ∈ List.range (colorCount p) := hj
      have hjSize := size_nat_value j
      have hjLt := List.mem_range.mp hj'
      have hcl := (haxis i hi).2 j hj'
      have heq : (vars y).length = clusterWidth p i j := rfl
      have hvar := hcl.1
      have hnode := hcl.2
      rw [← heq] at hvar hnode
      have hv := size_nat_value (vars y).length
      change size y + size (((vars y).length,(vars y).length,[],true,true) : MaskControl) + 4*(2*maskNodeCount (vars y).length (vars y).length) ≤ envelope E
      change (size (allocated x)+size j)+(size (vars y).length+(size (vars y).length+(1+(1+1))))+4*(2*maskNodeCount (vars y).length (vars y).length) ≤ envelope E
      unfold envelope
      omega

/-- The prepared counter has a fixed polynomial resource bound in
only its actual scheduled numerical dimensions. -/
theorem preparedCounter_polynomial_in_dimensions : ∃ F : Nat → Nat, PB F ∧
    ∀ (p : GIR.Geography.Prepared) (c E : Nat), p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      PhysicalDimensions (PolyTPreparationRun.encodePrepared p,c) E →
      (body PolyTContractionRun.machine).Runs (PolyTPreparationRun.encodePrepared p,c) (F E) (F E)
        (countWithScheme (GIR.Geography.preparedView p) c).toNat := by
  obtain ⟨F,hF,h⟩ := preparedCounter_polynomial_in_traversalDimensions
  exact ⟨fun E => F (envelope E),hF.comp envelope_pb,fun p c E hn hk hd =>
    h p c (envelope E) hn hk (traversalDimensions_of_physical _ _ hd)⟩

#print axioms traversalDimensions_of_physical
#print axioms preparedCounter_polynomial_in_dimensions
end GIR.Complexity.PolyTDenseTraversal
