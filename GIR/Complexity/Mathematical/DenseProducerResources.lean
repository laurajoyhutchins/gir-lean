import GIR.Complexity.Mathematical.DenseMassBridge
import GIR.Complexity.Mathematical.ProducerResources

/-! Candidate composition with the canonical coupled schedule. These are
allocation and reference-mass bounds, not a machine execution theorem. -/
namespace GIR.Complexity.Mathematical.DenseProducerResources
open GIR.Counting GIR.Algebra GIR.Algebra.OwnershipQuotient
open GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ProducerResources PreparedBatchProduction ScheduledBatchVolume

theorem scheduled_dense_dimensions (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (axis : Nat) (ha : axis < (preparedView (scheduledPrepared 1 r r N f)).width) :
    let D := cells (scheduledCap 1 r r N) axis
    let B := scheduledBucketExponent 1 r r N f
    let M := producerDimension r N f
    D ≤ M ∧ B ≤ M ∧ D*(B+2) ≤ M*(M+2) := by
  dsimp only
  have hd := producer_dimensions r N f hr hv
  dsimp only at hd
  have hc : scheduledCap 1 r r N ≤ 3*N := by
    unfold scheduledCap
    split
    · omega
    · simpa only [Nat.mul_one] using Nat.div_le_self (3*N) r
  have hk := scheduled_k_pos r (by omega)
  have hD : cells (scheduledCap 1 r r N) axis ≤ producerDimension r N f :=
    cells_le_producer_rectangle _ _ _ N f.length r (universalK (4*r))
      (producerDimension r N f) hc ha (by omega) hk hd.2.2.2.1
  exact ⟨hD, hd.2.2.1, fixedCellStorage_le _ _ _ hD hd.2.2.1⟩

/-- Actual dense cluster factors inherit the same admitted absolute mass. -/
theorem scheduled_dense_cluster_mass (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis color : Nat) (mask : Mask)
    (hc : color < (preparedView (scheduledPrepared 1 r r N f)).colors) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    arrayMass (schemeClusterDense s (s.unpack eta) (s.unpack gamma) axis
        (scheduledCap 1 r r N) color (s.incidences.zip mask)) ≤
      2^(colorExponent s (3*universalK (4*r)+1)) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  have h := scheduled_outer_factors r N f hr hv eta gamma he axis mask
  dsimp only at h
  have hm : schemeClusterSum s (s.unpack eta) (s.unpack gamma) axis color
      (s.incidences.zip mask) ∈ (List.range s.colors).map (fun j =>
        schemeClusterSum s (s.unpack eta) (s.unpack gamma) axis j (s.incidences.zip mask)) :=
    List.mem_map.mpr ⟨color,List.mem_range.mpr hc,rfl⟩
  exact Nat.le_trans (clusterDense_mass_le s (s.unpack eta) (s.unpack gamma) axis
      (scheduledCap 1 r r N) color (s.incidences.zip mask)) (h.2 _ hm).2.2

/-- The actual full dense contraction table inherits the existing
mathematical contraction mass bound, before ownership or cancellation.
No batch encoding or serialized-stream mass premise is needed. -/
theorem scheduled_dense_contract_mass (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis : Nat) (mask : Mask) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let cap := scheduledCap 1 r r N
    let xs := schemeContractTable s (s.unpack eta) (s.unpack gamma) axis cap mask
    xs.size = cells cap axis ∧
      arrayMass xs ≤ contractionMassBudget s (2^(3*universalK (4*r)+1)) ∧
      arrayMass xs ≤ 2^(scheduledContractionExponent 1 r r N f) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  let cap := scheduledCap 1 r r N
  have h := schemeContractTable_refines s (s.unpack eta) (s.unpack gamma) axis cap mask
  have hm := (refines_mass_le _ _ _ _ h).trans
    (scheduled_contract_polynomial_mass 1 r r N f (by omega) hv eta gamma he axis mask)
  exact ⟨h.1,hm,hm.trans (scheduled_contraction_exponent 1 r r N f)⟩

/-- The mathematical table output satisfies the fixed-width readout's
size and strict fit premises under the common producer dimension.
Prior signed bucket mass plus the unread table mass is still a
consumable invariant of the outer traversal, not a free premise
established by the table generator. -/
theorem scheduled_dense_table_admitted (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis : Nat) (ha : axis < (preparedView (scheduledPrepared 1 r r N f)).width)
    (mask : Mask) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let cap := scheduledCap 1 r r N
    let xs := schemeContractTable s (s.unpack eta) (s.unpack gamma) axis cap mask
    let B := scheduledBucketExponent 1 r r N f
    let M := producerDimension r N f
    xs.size = cells cap axis ∧ arrayMass xs < 2^(B+1) ∧
      cells cap axis ≤ M ∧ B+2 ≤ M+2 ∧
      ownedTable cap axis (arrayTable cap axis xs) =
        schemeContract s (s.unpack eta) (s.unpack gamma) axis cap mask := by
  dsimp only
  have h := scheduled_dense_contract_mass r N f hr hv eta gamma he axis mask
  have hd := scheduled_dense_dimensions r N f hr hv axis ha
  dsimp only at h hd
  have hb : scheduledContractionExponent 1 r r N f ≤ scheduledBucketExponent 1 r r N f := by
    unfold scheduledBucketExponent
    dsimp only
    exact Nat.le_add_left _ _
  have hm := h.2.2.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hb)
  have hp := Nat.two_pow_pos (scheduledBucketExponent 1 r r N f)
  refine ⟨h.1,?_,hd.1,Nat.add_le_add_right hd.2.1 2,?_⟩
  · rw [Nat.pow_succ]
    omega
  · exact schemeContractDense_eq _ _ _ _ _ _

/-- The same sublinear exponent and fixed polynomial envelope already
proved for the producer dimension also bounds the dense dimensions.
No new schedule or rate-dependent machine is introduced. -/
theorem uniform_dense_dimensions (C : Nat) :
    ∃ K : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : GIR.CNF.Formula, f.length ≤ 2*N+1 →
      validGraph N (f.map (List.map Prod.fst)) = true →
      ∀ axis < (preparedView (scheduledPrepared 1 (scheduleRate n) (scheduleRate n) N f)).width,
        let E := K*(n+3)^75*2^(H n)
        let D := cells (scheduledCap 1 (scheduleRate n) (scheduleRate n) N) axis
        let B := scheduledBucketExponent 1 (scheduleRate n) (scheduleRate n) N f
        D ≤ E ∧ B ≤ E ∧ D*(B+2) ≤ E*(E+2) := by
  obtain ⟨K,H,hH,hE⟩ := uniform_producerDimension C
  refine ⟨K,H,hH,?_⟩
  intro n N hN f hf hv axis ha
  have hd := scheduled_dense_dimensions (scheduleRate n) N f (scheduleRate_ge n) hv axis ha
  dsimp only at hd ⊢
  have hM := hE n N hN f hf
  have hD := Nat.le_trans hd.1 hM
  have hB := Nat.le_trans hd.2.1 hM
  exact ⟨hD,hB,fixedCellStorage_le _ _ _ hD hB⟩

#print axioms scheduled_dense_dimensions
#print axioms scheduled_dense_cluster_mass
#print axioms scheduled_dense_contract_mass
#print axioms scheduled_dense_table_admitted
#print axioms uniform_dense_dimensions
end GIR.Complexity.Mathematical.DenseProducerResources
