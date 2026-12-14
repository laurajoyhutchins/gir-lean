import GIR.Complexity.Composition.PolyTContractionBound
import GIR.Complexity.Composition.PolyTDenseTraversalResources
import GIR.Complexity.Representation.EncodedSize
import GIR.Complexity.Composition.PolyTVisitComposition
import Mathlib.Tactic.Linarith

/-! The complete prepared-data counter, on its actual input dimensions.
This discharges the executable contraction-run premise of the outer
traversal. Only numerical schedule bounds and the existing functional
model-count identity are needed for the leaf's uniform theorem. -/
namespace GIR.Complexity.PolyTDenseTraversal
open Groundwork GIR.Counting GIR.Geography GIR.RobustRetrieval GIR.Algebra.OwnershipQuotient
open PolyTContractionRun PolyTPreparationRun ProducerControl PolyTTraversal

def TraversalDimensions (p : PreparedOutput) (E : Nat) : Prop :=
  contextBudget p + size ((incidences p,p.2,[],true,true) : MaskControl) +
    size ((radices p,[],[],true,true) : ChoiceControl) + size (width p) +
    maskVisits p + adviceVisits p + width p ≤ E ∧
  ∀ e ∈ digits p, ∀ i ∈ List.range (width p), ∀ g ∈ digits p, ∀ m ∈ selections p,
    DimensionBound ((((p,e),i),g),m) E

private def Within (b : Budget) (N : Nat) : Prop := b.time ≤ N ∧ b.space ≤ N ∧ b.bits ≤ N
private def liftBudget (E N : Nat) : Nat := (E+1)*(N+10)+10*E+10

private theorem sumBudget_le (J N E : Nat) (hJ : J ≤ E) :
    sumBudget J N ≤ 5+E*(N+5) := by
  unfold sumBudget
  apply (min_le_left _ _).trans
  have h : len (0:Int) = 5 := rfl
  rw [h]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hJ) _

/-- Every cursor layer has the same time and signed-result bounds;
only the context and per-visit space overhead differ. -/
private theorem cursorBudget_within (b : Budget) (J C R E N : Nat)
    (hJ : J ≤ E) (hC : C ≤ E) (hR : R ≤ 5*E) (hb : Within b N) :
    Within (cursorBudget J C R b) (liftBudget E N) := by
  obtain ⟨hT,hS,hB⟩ := hb
  have hs := sumBudget_le J b.bits E hJ
  have hsum := hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left E (Nat.add_le_add_right hB 5)) 5)
  have ht := Nat.mul_le_mul hJ (Nat.add_le_add_right hT 1)
  unfold Within liftBudget cursorBudget
  dsimp only
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hsum ht ⊢
  omega

private theorem maskBudget_within (p : PreparedOutput) (b : Budget) (E N : Nat)
    (h : TraversalDimensions p E) (hb : Within b N) : Within (maskBudget p b) (liftBudget E N) := by
  obtain ⟨h,_⟩ := h
  exact cursorBudget_within b (maskVisits p)
    (contextBudget p+size ((incidences p,p.2,[],true,true) : MaskControl))
    (min (4*maskVisits p) (maskCursorBound (incidences p) p.2)) E N (by omega) (by omega)
    (by have hh := min_le_left (4*maskVisits p) (maskCursorBound (incidences p) p.2); omega) hb

private theorem choiceBudget_within (p : PreparedOutput) (b : Budget) (E N : Nat)
    (h : TraversalDimensions p E) (hb : Within b N) : Within (choiceBudget p b) (liftBudget E N) := by
  obtain ⟨h,_⟩ := h
  exact cursorBudget_within b (adviceVisits p)
    (contextBudget p+size ((radices p,[],[],true,true) : ChoiceControl))
    (min (5*adviceVisits p) (choiceCursorBound (radices p))) E N (by omega) (by omega)
    (by have hh := min_le_left (5*adviceVisits p) (choiceCursorBound (radices p)); omega) hb

private theorem axisBudget_within (p : PreparedOutput) (b : Budget) (E N : Nat)
    (h : TraversalDimensions p E) (hb : Within b N) : Within (axisBudget p b) (liftBudget E N) := by
  obtain ⟨h,_⟩ := h
  exact cursorBudget_within b (width p) (contextBudget p+size (width p))
    0 E N (by omega) (by omega) (by omega) hb

/-- Polynomiality is derived from the same sequence used for evaluating
the numeric bounds, using one proof per local envelope operation. -/
private theorem fold_lift_pb (ks : List CursorLayer) (f : Nat → Nat → Nat)
    (hstep : ∀ B : Nat → Nat, PB B → PB (fun E => f E (B E)))
    (B : Nat → Nat) (hB : PB B) :
    PB (fun E => ks.foldl (fun N _ => f E N) (B E)) := by
  induction ks generalizing B with
  | nil => exact hB
  | cons k ks ih => exact ih (fun E => f E (B E)) (hstep B hB)

private def fullBudget (B : Nat → Nat) (E : Nat) : Nat :=
  traversalLayers.foldl (fun N _ => liftBudget E N) (B E)
private theorem lift_pb {B : Nat → Nat} (hB : PB B) : PB (fun E => liftBudget E (B E)) :=
  (((PB.id'.add (PB.const 1)).mul (hB.add (PB.const 10))).add ((PB.const 10).mul PB.id')).add (PB.const 10)
private theorem full_pb {B : Nat → Nat} (hB : PB B) : PB (fullBudget B) :=
  fold_lift_pb traversalLayers liftBudget (fun _ h => lift_pb h) B hB

/-- Storage and returned signed bit length do not multiply by visit count.
The remaining E allowance includes the existing context and cursor bounds. -/
private def StorageWithin (b : Budget) (N : Nat) : Prop :=
  b.space ≤ N ∧ b.bits ≤ N

private def liftStorage (E N : Nat) : Nat := 4*N+9*E+25

private theorem cursorBudget_storage (b : Budget) (J C R E N : Nat)
    (hJ : J ≤ E) (hC : C ≤ E) (hR : R ≤ 5*E) (hb : StorageWithin b N) :
    StorageWithin (cursorBudget J C R b) (liftStorage E N) := by
  have hj : Nat.size J ≤ J := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs : sumBudget J b.bits ≤ 3*(b.bits+5+Nat.size J+1)+5 := by
    unfold sumBudget
    have h : len (0:Int) = 5 := rfl
    rw [h]
    exact min_le_right _ _
  obtain ⟨hS,hB⟩ := hb
  unfold StorageWithin cursorBudget liftStorage
  dsimp only
  omega

private theorem maskBudget_storage (p : PreparedOutput) (b : Budget) (E N : Nat)
    (h : TraversalDimensions p E) (hb : StorageWithin b N) :
    StorageWithin (maskBudget p b) (liftStorage E N) := by
  obtain ⟨h,_⟩ := h
  exact cursorBudget_storage b (maskVisits p)
    (contextBudget p+size ((incidences p,p.2,[],true,true) : MaskControl))
    (min (4*maskVisits p) (maskCursorBound (incidences p) p.2)) E N
    (by omega) (by omega)
    (by have hh := min_le_left (4*maskVisits p) (maskCursorBound (incidences p) p.2); omega) hb

private theorem choiceBudget_storage (p : PreparedOutput) (b : Budget) (E N : Nat)
    (h : TraversalDimensions p E) (hb : StorageWithin b N) :
    StorageWithin (choiceBudget p b) (liftStorage E N) := by
  obtain ⟨h,_⟩ := h
  exact cursorBudget_storage b (adviceVisits p)
    (contextBudget p+size ((radices p,[],[],true,true) : ChoiceControl))
    (min (5*adviceVisits p) (choiceCursorBound (radices p))) E N
    (by omega) (by omega)
    (by have hh := min_le_left (5*adviceVisits p) (choiceCursorBound (radices p)); omega) hb

private theorem axisBudget_storage (p : PreparedOutput) (b : Budget) (E N : Nat)
    (h : TraversalDimensions p E) (hb : StorageWithin b N) :
    StorageWithin (axisBudget p b) (liftStorage E N) := by
  obtain ⟨h,_⟩ := h
  exact cursorBudget_storage b (width p) (contextBudget p+size (width p))
    0 E N (by omega) (by omega) (by omega) hb

private def fullStorage (B : Nat → Nat) (E : Nat) : Nat :=
  traversalLayers.foldl (fun N _ => liftStorage E N) (B E)

private theorem liftStorage_pb {B : Nat → Nat} (hB : PB B) :
    PB (fun E => liftStorage E (B E)) :=
  (((PB.const 4).mul hB).add ((PB.const 9).mul PB.id')).add (PB.const 25)

private theorem fullStorage_pb {B : Nat → Nat} (hB : PB B) :
    PB (fullStorage B) :=
  fold_lift_pb traversalLayers liftStorage (fun _ h => liftStorage_pb h) B hB

private def foldStoragePolynomial (ks : List CursorLayer) {B : Nat → Nat}
    (w : PBWitness B) :
    PBWitness (fun E => ks.foldl (fun N _ => liftStorage E N) (B E)) :=
  match ks with
  | [] => w
  | _ :: rest =>
    foldStoragePolynomial rest
      ((((PBWitness.const 4).mul w).add ((PBWitness.const 9).mul PBWitness.id')).add
        (PBWitness.const 25))

def fullStoragePolynomial {B : Nat → Nat} (w : PBWitness B) :
    PBWitness (fullStorage B) := foldStoragePolynomial traversalLayers w

private def liftTime (E N : Nat) : Nat := E*(N+1)

private theorem liftTime_pb {B : Nat → Nat} (hB : PB B) :
    PB (fun E => liftTime E (B E)) :=
  PB.id'.mul (hB.add (PB.const 1))

/-- Four nested cursor layers. The visit envelope V need not be the
larger dimension envelope E used by the contraction resource proof. -/
def traversalTimeWithLocalVisits (A W V : Nat) : Nat :=
  traversalLayers.foldl (fun N _ => liftTime V N) (contractionTimeWithVisits A W)

/-- Compatibility envelope when allocation and local visits share a bound. -/
def traversalTimeWithVisits (E V : Nat) : Nat :=
  traversalTimeWithLocalVisits E E V

/-- Common-dimension compatibility allowance. -/
def traversalTimeBound (E : Nat) : Nat := traversalTimeWithVisits E E

theorem traversalTimeBound_poly : PB traversalTimeBound :=
  fold_lift_pb traversalLayers liftTime (fun _ h => liftTime_pb h)
    contractionTimeBound contractionTimeBound_poly

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
/-- Separate step and state-size envelopes of the same prepared counter.
The common envelope is retained for existing callers. -/
theorem preparedCounter_polynomial_in_traversalDimensions_with_local_visits_of
    (w : IncrementBound) :
    let F := fullStorage (contractionBudget w.bound)
    let G := fullBudget (contractionBudget w.bound)
    
    ∀ (p : Prepared) (c E A W V : Nat), p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      TraversalDimensions (encodePrepared p,c) E →
      A ≤ E → W ≤ E →
      (∀ e ∈ digits (encodePrepared p,c), ∀ i ∈ List.range (width (encodePrepared p,c)),
        ∀ g ∈ digits (encodePrepared p,c), ∀ m ∈ selections (encodePrepared p,c),
        let x : ContractInput := (((((encodePrepared p,c),e),i),g),m)
        axis x+1+cells (cap x) (axis x) ≤ A ∧
        colors (allocated x) ≤ W ∧
        (∀ j ∈ List.range (colors (allocated x)),
          let y : ClusterInput := (allocated x,j)
          2*maskNodeCount (vars y).length (vars y).length ≤ W)) →
      maskVisits (encodePrepared p,c) ≤ V →
      adviceVisits (encodePrepared p,c) ≤ V →
      width (encodePrepared p,c) ≤ V →
      (body PolyTContractionRun.machine).Runs (encodePrepared p,c)
        (traversalTimeWithLocalVisits A W V) (F E) (countWithScheme (preparedView p) c).toNat ∧
      (body PolyTContractionRun.machine).Runs (encodePrepared p,c) (G E) (G E)
        (countWithScheme (preparedView p) c).toNat := by
  let B := contractionBudget w.bound
  obtain ⟨hT,h⟩ := contraction_polynomial_in_dimensions_with_visits_of w
  intro p c E A W V hn hk hd hAE hWE hLocal hm ha hw
  let q : PreparedOutput := (encodePrepared p,c)
  let b : Budget := ⟨contractionTimeWithVisits A W,B E,B E⟩
  have hR : ContractRuns PolyTContractionRun.machine q (specification p c) b := by
    intro e he i hi g hg m hm
    obtain ⟨hA,hW,hCluster⟩ := hLocal e he i hi g hg m hm
    exact h p c e g i m E A W hn hk (hd.2 e he i hi g hg m hm) hA hW hCluster
  have hr := body_runs_exact PolyTContractionRun.machine p c b hR
  have htime : contractionTimeWithVisits A W ≤ contractionTimeBound E := by
    have hmul := Nat.mul_le_mul hWE (show 2*W+1 ≤ 2*E+1 by omega)
    unfold contractionTimeWithVisits contractionTimeBound
    omega
  have h0 : Within b (B E) := ⟨htime.trans (hT E),le_rfl,le_rfl⟩
  have h4 : Within (totalBudget q b) (fullBudget B E) :=
    fold_resource_bound (layerBudget q) (fun N _ => liftBudget E N) Within
      traversalLayers b (B E) h0 (by
        intro k _ z N hz
        cases k with
        | mask => exact maskBudget_within q z E N hd hz
        | advice => exact choiceBudget_within q z E N hd hz
        | axis => exact axisBudget_within q z E N hd hz)
  have ht4 : (totalBudget q b).time ≤ traversalTimeWithLocalVisits A W V :=
    fold_resource_bound (layerBudget q) (fun N _ => liftTime V N)
      (fun z N => z.time ≤ N) traversalLayers b (contractionTimeWithVisits A W) le_rfl (by
        intro k _ z N hz
        cases k with
        | mask => exact Nat.mul_le_mul hm (Nat.add_le_add_right hz 1)
        | advice => exact Nat.mul_le_mul ha (Nat.add_le_add_right hz 1)
        | axis => exact Nat.mul_le_mul hw (Nat.add_le_add_right hz 1))
  have hs4 : StorageWithin (totalBudget q b) (fullStorage B E) :=
    fold_resource_bound (layerBudget q) (fun N _ => liftStorage E N) StorageWithin
      traversalLayers b (B E) ⟨le_rfl,le_rfl⟩ (by
        intro k _ z N hz
        cases k with
        | mask => exact maskBudget_storage q z E N hd hz
        | advice => exact choiceBudget_storage q z E N hd hz
        | axis => exact axisBudget_storage q z E N hd hz)
  exact ⟨hr.mono ht4 hs4.1,hr.mono h4.1 h4.2.1⟩

theorem preparedCounter_polynomial_in_traversalDimensions_with_local_visits :
    ∃ F G : Nat → Nat, PB F ∧ PB G ∧
    ∀ (p : Prepared) (c E A W V : Nat), p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      TraversalDimensions (encodePrepared p,c) E →
      A ≤ E → W ≤ E →
      (∀ e ∈ digits (encodePrepared p,c), ∀ i ∈ List.range (width (encodePrepared p,c)),
        ∀ g ∈ digits (encodePrepared p,c), ∀ m ∈ selections (encodePrepared p,c),
        let x : ContractInput := (((((encodePrepared p,c),e),i),g),m)
        axis x+1+cells (cap x) (axis x) ≤ A ∧
        colors (allocated x) ≤ W ∧
        (∀ j ∈ List.range (colors (allocated x)),
          let y : ClusterInput := (allocated x,j)
          2*maskNodeCount (vars y).length (vars y).length ≤ W)) →
      maskVisits (encodePrepared p,c) ≤ V →
      adviceVisits (encodePrepared p,c) ≤ V →
      width (encodePrepared p,c) ≤ V →
      (body PolyTContractionRun.machine).Runs (encodePrepared p,c)
        (traversalTimeWithLocalVisits A W V) (F E) (countWithScheme (preparedView p) c).toNat ∧
      (body PolyTContractionRun.machine).Runs (encodePrepared p,c) (G E) (G E)
        (countWithScheme (preparedView p) c).toNat := by
  obtain ⟨w⟩ := incrementBound_nonempty
  let B := contractionBudget w.bound
  let hB := contractionBudgetPolynomial w.polynomial
  exact ⟨fullStorage B,fullBudget B,(fullStoragePolynomial hB).toPB,
    full_pb hB.toPB,preparedCounter_polynomial_in_traversalDimensions_with_local_visits_of w⟩

theorem preparedCounter_polynomial_in_traversalDimensions_with_visits :
    ∃ F G : Nat → Nat, PB F ∧ PB G ∧
    ∀ (p : Prepared) (c E V : Nat), p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      TraversalDimensions (encodePrepared p,c) E →
      maskVisits (encodePrepared p,c) ≤ V →
      adviceVisits (encodePrepared p,c) ≤ V →
      width (encodePrepared p,c) ≤ V →
      (body PolyTContractionRun.machine).Runs (encodePrepared p,c)
        (traversalTimeWithVisits E V) (F E) (countWithScheme (preparedView p) c).toNat ∧
      (body PolyTContractionRun.machine).Runs (encodePrepared p,c) (G E) (G E)
        (countWithScheme (preparedView p) c).toNat := by
  obtain ⟨F,G,hF,hG,h⟩ := preparedCounter_polynomial_in_traversalDimensions_with_local_visits
  refine ⟨F,G,hF,hG,?_⟩
  intro p c E V hn hk hd hm ha hw
  apply h p c E E E V hn hk hd le_rfl le_rfl ?_ hm ha hw
  intro e he i hi g hg m hm
  obtain ⟨_,_,hA,_,hW,hCluster⟩ := hd.2 e he i hi g hg m hm
  exact ⟨hA,hW,fun j hj => by have hh := hCluster j hj; dsimp only at hh ⊢; omega⟩

theorem preparedCounter_polynomial_in_traversalDimensions_split :
    ∃ F G : Nat → Nat, PB F ∧ PB G ∧
    ∀ (p : Prepared) (c E : Nat), p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      TraversalDimensions (encodePrepared p,c) E →
      (body PolyTContractionRun.machine).Runs (encodePrepared p,c)
        (traversalTimeBound E) (F E) (countWithScheme (preparedView p) c).toNat ∧
      (body PolyTContractionRun.machine).Runs (encodePrepared p,c) (G E) (G E)
        (countWithScheme (preparedView p) c).toNat := by
  obtain ⟨F,G,hF,hG,h⟩ := preparedCounter_polynomial_in_traversalDimensions_with_visits
  refine ⟨F,G,hF,hG,?_⟩
  intro p c E hn hk hd
  have hb := hd.1
  exact h p c E E hn hk hd (by omega) (by omega) (by omega)

theorem preparedCounter_polynomial_in_traversalDimensions : ∃ F : Nat → Nat, PB F ∧
    ∀ (p : Prepared) (c E : Nat), p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      TraversalDimensions (encodePrepared p,c) E →
      (body PolyTContractionRun.machine).Runs (encodePrepared p,c) (F E) (F E)
        (countWithScheme (preparedView p) c).toNat := by
  obtain ⟨F,G,hF,hG,h⟩ := preparedCounter_polynomial_in_traversalDimensions_split
  exact ⟨G,hG,fun p c E hn hk hd => (h p c E hn hk hd).2⟩

#print axioms preparedCounter_polynomial_in_traversalDimensions_split
#print axioms preparedCounter_polynomial_in_traversalDimensions
end GIR.Complexity.PolyTDenseTraversal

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
  have hwidth := EncodedSize.size_nat_value (width p)
  have hcap := EncodedSize.size_nat_value p.2
  have hinc := EncodedSize.size_nat_value (incidences p)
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
    have hiSize := EncodedSize.size_nat_value i
    have hmL := ((boundedWeightMasks_mem_iff (incidences p) p.2 m).mp hm).1
    have hmSize := EncodedSize.size_mask m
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
      have hjSize := EncodedSize.size_nat_value j
      have hjLt := List.mem_range.mp hj'
      have hcl := (haxis i hi).2 j hj'
      have heq : (vars y).length = clusterWidth p i j := rfl
      have hvar := hcl.1
      have hnode := hcl.2
      rw [← heq] at hvar hnode
      have hv := EncodedSize.size_nat_value (vars y).length
      change size y + size (((vars y).length,(vars y).length,[],true,true) : MaskControl) + 4*(2*maskNodeCount (vars y).length (vars y).length) ≤ envelope E
      change (size (allocated x)+size j)+(size (vars y).length+(size (vars y).length+(1+(1+1))))+4*(2*maskNodeCount (vars y).length (vars y).length) ≤ envelope E
      unfold envelope
      omega

/-- The separate step allowance expressed in scheduled physical dimensions. -/
def preparedTimeBound (E : Nat) : Nat := traversalTimeWithLocalVisits (2*E+1) E E

theorem preparedTimeBound_poly : PB preparedTimeBound := by
  have hbase : PB (fun E => contractionTimeWithVisits (2*E+1) E) :=
    ((((PB.const 2).mul PB.id').add (PB.const 1)).add (PB.const 1)).add
      (((PB.id'.mul (((PB.const 2).mul PB.id').add (PB.const 1))).add
        (PB.const 1)).add (PB.const 1))
  exact fold_lift_pb traversalLayers liftTime (fun _ h => liftTime_pb h)
    (fun E => contractionTimeWithVisits (2*E+1) E) hbase

private theorem liftTime_monomial (E N C k : Nat)
    (h : N ≤ C*(E+1)^k) : liftTime E N ≤ (C+1)*(E+1)^(k+1) := by
  have hp : 1 ≤ (E+1)^k := Nat.one_le_pow _ _ (by omega)
  have hN : N+1 ≤ (C+1)*(E+1)^k := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  calc
    liftTime E N ≤ (E+1)*((C+1)*(E+1)^k) :=
      Nat.mul_le_mul (by omega) hN
    _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- Automatically accumulate the coefficient and degree of a time
envelope over any number of sequentially nested cursor layers. -/
private theorem fold_time_monomial (ks : List CursorLayer) (E N C k : Nat)
    (h : N ≤ C*(E+1)^k) :
    ks.foldl (fun n _ => liftTime E n) N ≤ (C+ks.length)*(E+1)^(k+ks.length) := by
  induction ks generalizing N C k with
  | nil => simpa using h
  | cons l ls ih =>
    have hh := ih (liftTime E N) (C+1) (k+1) (liftTime_monomial E N C k h)
    change ls.foldl (fun n _ => liftTime E n) (liftTime E N) ≤
      (C+(ls.length+1))*(E+1)^(k+(ls.length+1))
    rw [show C+(ls.length+1) = C+1+ls.length by omega,
      show k+(ls.length+1) = k+1+ls.length by omega]
    exact hh

/-- Computed numerical envelope from the local contraction certificate
and the shared list of traversal layers. -/
def preparedTimeCoefficient : Nat := 4+traversalLayers.length
def preparedTimeDegree : Nat := 2+traversalLayers.length

/-- Explicit coefficient and degree for the prepared step allowance.
The quadratic dimension conversion is needed for storage, not visit counts. -/
theorem preparedTimeBound_le (E : Nat) :
    preparedTimeBound E ≤ preparedTimeCoefficient*(E+1)^preparedTimeDegree := by
  have hbase : contractionTimeWithVisits (2*E+1) E ≤ 4*(E+1)^2 := by
    unfold contractionTimeWithVisits
    nlinarith
  exact fold_time_monomial traversalLayers E _ 4 2 hbase

/-- Exact storage allowance obtained from the assignment-output bound. -/
def preparedSpaceBound (w : IncrementBound) (E : Nat) : Nat :=
  fullStorage (contractionBudget w.bound) (envelope E)

def preparedSpacePolynomial (w : IncrementBound) :
    PBWitness (preparedSpaceBound w) :=
  (fullStoragePolynomial (contractionBudgetPolynomial w.polynomial)).comp
    ((((PBWitness.id'.add (PBWitness.const 5)).mul
        (PBWitness.id'.add (PBWitness.const 3))).add
      ((PBWitness.const 40).mul PBWitness.id')).add (PBWitness.const 100))

theorem preparedCounter_polynomial_in_dimensions_split_of (w : IncrementBound) :
    
    ∀ (p : GIR.Geography.Prepared) (c E : Nat), p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      PhysicalDimensions (PolyTPreparationRun.encodePrepared p,c) E →
      (body PolyTContractionRun.machine).Runs (PolyTPreparationRun.encodePrepared p,c)
        (preparedTimeBound E) (preparedSpaceBound w E) (countWithScheme (GIR.Geography.preparedView p) c).toNat := by
  have h := preparedCounter_polynomial_in_traversalDimensions_with_local_visits_of w
  intro p c E hn hk hd
  have hb := hd.1
  have hAE : 2*E+1 ≤ envelope E := by unfold envelope; omega
  have hWE : E ≤ envelope E := by omega
  have hLocal : ∀ e ∈ digits (encodePrepared p,c), ∀ i ∈ List.range (width (encodePrepared p,c)),
      ∀ g ∈ digits (encodePrepared p,c), ∀ m ∈ selections (encodePrepared p,c),
      let x : ContractInput := (((((encodePrepared p,c),e),i),g),m)
      axis x+1+cells (cap x) (axis x) ≤ 2*E+1 ∧
      colors (allocated x) ≤ E ∧
      (∀ j ∈ List.range (colors (allocated x)),
        let y : ClusterInput := (allocated x,j)
        2*maskNodeCount (vars y).length (vars y).length ≤ E) := by
    intro e he i hi g hg m hm
    let q : PreparedOutput := (encodePrepared p,c)
    have hc := (hd.2 i hi).1
    have hi' := List.mem_range.mp hi
    have hbase := hd.1
    change size q + size (radices q) + width q + incidences q + q.2 + colorCount q +
      adviceVisits q + maskVisits q ≤ E at hbase
    refine ⟨?_,?_,?_⟩
    · change i+1+cells c i ≤ 2*E+1
      change cells c i ≤ E at hc
      change i < width q at hi'
      omega
    · change colorCount q ≤ E
      omega
    · intro j hj
      change j ∈ List.range (colorCount q) at hj
      change 2*maskNodeCount (clusterWidth q i j) (clusterWidth q i j) ≤ E
      exact ((hd.2 i hi).2 j hj).2
  exact (h p c (envelope E) (2*E+1) E E hn hk (traversalDimensions_of_physical _ _ hd)
    hAE hWE hLocal (by omega) (by omega) (by omega)).1

theorem preparedCounter_polynomial_in_dimensions_split :
    ∃ F : Nat → Nat, PB F ∧
    ∀ (p : GIR.Geography.Prepared) (c E : Nat), p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      PhysicalDimensions (PolyTPreparationRun.encodePrepared p,c) E →
      (body PolyTContractionRun.machine).Runs (PolyTPreparationRun.encodePrepared p,c)
        (preparedTimeBound E) (F E) (countWithScheme (GIR.Geography.preparedView p) c).toNat := by
  obtain ⟨w⟩ := incrementBound_nonempty
  exact ⟨preparedSpaceBound w,(preparedSpacePolynomial w).toPB,
    preparedCounter_polynomial_in_dimensions_split_of w⟩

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

#print axioms preparedTimeBound_le
#print axioms preparedCounter_polynomial_in_dimensions_split
#print axioms traversalDimensions_of_physical
#print axioms preparedCounter_polynomial_in_dimensions
end GIR.Complexity.PolyTDenseTraversal
