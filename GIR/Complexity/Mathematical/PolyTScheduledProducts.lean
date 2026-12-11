import GIR.Complexity.Polynomial.PolyTBoundedProduct
import GIR.Complexity.Mathematical.ProducerResources
import GIR.Counting.FactorDescriptors

/-! Scheduled product prefixes fit a fixed polynomial in the already
proved producer dimension. No new asymptotic estimate or physical
instruction is needed. This bounds values, not producer execution. -/
namespace GIR.Complexity.Mathematical.PolyTScheduledProducts
open Groundwork GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ProducerResources PolyTBoundedProduct

/-- The recovered semantic descriptor traversal evaluates to exactly the
existing ordered cluster factors. Keep this bridge downstream of counting. -/
theorem factorDescriptors_clusterFactors (s : Scheme I H) (eta : H) (axis color : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) :
    (factorDescriptors s axis color selected).map (factorDescriptorValue s eta axis selected x) =
      (GIR.Complexity.clusterFactors s eta axis color selected x).map some := by
  simpa only [GIR.Complexity.clusterFactors] using
    factorDescriptors_values s eta axis color selected x

/-- Typed row bound recovered from #221's row dimensions, using the
compiler's existing binary-natural/list encoding rather than its old archive. -/
theorem prepared_rows_len (p : Prepared) (N W C : Nat)
    (hn : p.placement.variables.length ≤ N)
    (hw : ∀ row ∈ p.placement.variables, row.length ≤ W)
    (hc : ∀ row ∈ p.placement.variables, ∀ c ∈ row, Nat.size c ≤ C) :
    len p.placement.variables ≤ N*(W*(3*C+4)+4)+2 := by
  have hrow : ∀ row ∈ p.placement.variables, len row + 2 ≤ W*(3*C+4)+4 := by
    intro row hr
    have h := list_len_bound row (3*C+4) (by
      intro c hm
      have hs := hc row hr c hm
      rw [len_nat]
      omega)
    have hm := Nat.mul_le_mul_right (3*C+4) (hw row hr)
    omega
  exact (list_len_bound _ _ hrow).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 2)

/-- Selected coordinates retain the actual row order; their encoded size
is bounded directly by the same coordinate widths and row count. -/
theorem prepared_column_len (p : Prepared) (axis N C : Nat)
    (hn : p.placement.variables.length ≤ N)
    (ha : ∀ row ∈ p.placement.variables, axis < row.length)
    (hc : ∀ row ∈ p.placement.variables, ∀ c ∈ row, Nat.size c ≤ C) :
    len (p.placement.variables.map fun row => row[axis]!) ≤ N*(3*C+4)+2 := by
  have h := list_len_bound (p.placement.variables.map fun row => row[axis]!) (3*C+4) (by
    intro c hm
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hm
    have hi := ha row hr
    have hs := hc row hr row[axis] (List.getElem_mem hi)
    rw [getElem!_pos row axis hi, len_nat]
    omega)
  rw [List.length_map] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 2)

#print axioms factorDescriptors_clusterFactors
#print axioms prepared_rows_len
#print axioms prepared_column_len

/-- Typed selector dimensions recovered from #233. Charge each actual
slot occurrence, not deduplicated variable IDs. No block/key archive
is generated or assumed preloaded. -/
def selectorMaskBound (W : Nat) : Nat :=
  W*(max (len true) (len false)+2)+2

theorem selector_mask_len (u : Mask) (W : Nat) (hw : u.length ≤ W) :
    len u ≤ selectorMaskBound W := by
  have h := list_len_bound u (max (len true) (len false)+2) (by
    intro v _
    cases v
    · exact Nat.add_le_add_right (Nat.le_max_right _ _) _
    · exact Nat.add_le_add_right (Nat.le_max_left _ _) _)
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) 2)

/-- The guard reads the mask and variable ID of every slot in its
original order. V is the binary width of the ID, not its unary value. -/
theorem selector_slots_len (b : List Slot) (W V B : Nat)
    (hb : b.length ≤ B)
    (hs : ∀ s ∈ b, s.mask.length ≤ W ∧ Nat.size s.edge.2 ≤ V) :
    len (b.map fun s => (s.mask,s.edge.2)) ≤
      B*(selectorMaskBound W+3*V+10)+2 := by
  have h := list_len_bound (b.map fun s => (s.mask,s.edge.2))
    (selectorMaskBound W+3*V+10) (by
      intro t ht
      obtain ⟨s,hm,rfl⟩ := List.mem_map.mp ht
      have hm' := selector_mask_len s.mask W (hs s hm).1
      have hv := (hs s hm).2
      rw [len_pair,len_nat]
      omega)
  rw [List.length_map] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hb) 2)

/-- Only the first slot supplies the two labels used by localChecks.
The empty block contributes no label pair. Bound the actual projection,
without duplicating the labels at every slot or every key. -/
theorem selector_labels_len (b : List Slot) (W C : Nat)
    (hs : ∀ s ∈ b, s.labels.1.length ≤ W ∧ s.labels.2.length ≤ W ∧
      (∀ c ∈ s.labels.1, Nat.size c ≤ C) ∧
      (∀ c ∈ s.labels.2, Nat.size c ≤ C)) :
    len ((b.take 1).map Slot.labels) ≤ 2*(W*(3*C+4)+2)+10 := by
  have address (a : List Nat) (ha : a.length ≤ W)
      (hc : ∀ c ∈ a, Nat.size c ≤ C) : len a ≤ W*(3*C+4)+2 := by
    have h := list_len_bound a (3*C+4) (by
      intro c hm
      have hc' := hc c hm
      rw [len_nat]
      omega)
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) 2)
  cases b with
  | nil =>
    simp only [List.take_nil,List.map_nil,len_nil]
    omega
  | cons s bs =>
    obtain ⟨hl,hr,hcl,hcr⟩ := hs s (by simp)
    have h₁ := address s.labels.1 hl hcl
    have h₂ := address s.labels.2 hr hcr
    rcases s with ⟨edge, block, ⟨left, right⟩, mask⟩
    have hleft : len left ≤ W*(3*C+4)+2 := h₁
    have hright : len right ≤ W*(3*C+4)+2 := h₂
    change len [(left, right)] ≤ _
    rw [len_cons, len_pair, len_nil]
    simp only [Prod.fst, Prod.snd]
    clear h₁ h₂
    omega

/-- Preserve the original block/key multiplicity. This is the existing
semantic domain count, not a new materialized Cartesian product. -/
theorem selector_visits (p : Prepared) :
    (hintDomains p).length = p.blocks.length*p.keys.length :=
  hintDomains_width p

#print axioms selector_mask_len
#print axioms selector_slots_len
#print axioms selector_labels_len
#print axioms selector_visits

def prefixBudget (M : Nat) : Nat :=
  M * (M * (3*(M+1)+4) + 3*M + 16) + 2

theorem prefixBudget_pb : PB prefixBudget := by
  unfold prefixBudget
  have hC : PB (fun n => 3*(n+1)+4) :=
    ((PB.const 3).mul (PB.id'.add (PB.const 1))).add (PB.const 4)
  have hT : PB (fun n => n*(3*(n+1)+4)+3*n+16) :=
    ((PB.id'.mul hC).add ((PB.const 3).mul PB.id')).add (PB.const 16)
  exact (PB.id'.mul hT).add (PB.const 2)

/-- A single numerical interface for both the inner and outer products.
The caller supplies only the dimensions already established for the
factor list. -/
theorem prefix_budget (u D G M Q : Nat) (ps : List Poly)
    (hw : u ≤ M) (hlog : upperExponent G ≤ M)
    (hK : (G+1)^u ≤ M) (hD : ps.length*D ≤ G)
    (hB : ps.length*Q ≤ M)
    (hf : ∀ p ∈ ps, KeysWithin (BoundedKey u D) p ∧
      coefficientMass p ≤ 2^Q) (k : Nat) :
    len (product u (ps.take k)) ≤ prefixBudget M := by
  have hk : (ps.length*D+1)^u ≤ M :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right hD 1) u).trans hK
  have hm (j : Nat) : (((ps.take j).map coefficientMass).prod) ≤ 2^M := by
    have hlen := List.length_take_le' j ps
    calc
      _ ≤ (2^Q)^(ps.take j).length := prod_le_pow _ _ _
        (fun p hp => (hf p (List.mem_of_mem_take hp)).2)
      _ = 2^(Q*(ps.take j).length) := (Nat.pow_mul 2 Q _).symm
      _ ≤ 2^M := Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_comm Q]
        exact (Nat.mul_le_mul_right Q hlen).trans hB)
  have h := product_prefix_len u D M M ps (fun p hp => (hf p hp).1) hk hm k
  have hG : G ≤ 2^M :=
    (le_two_pow_upperExponent G).trans (Nat.pow_le_pow_right (by decide) hlog)
  have hsize : Nat.size (ps.length*D) ≤ M+1 := by
    rw [Nat.size_le, pow_succ]
    have h := hD.trans hG
    have hp : 0 < 2^M := Nat.two_pow_pos _
    omega
  apply h.trans
  unfold encodedEnvelope prefixBudget
  gcongr

theorem scheduled_inner_prefix (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta : List Int) (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis color : Nat) (mask : Mask) (x : Nat → Bool) (k : Nat) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
    len (product s.width (fs.take k)) ≤ prefixBudget (producerDimension r N f) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
  let b := 3*universalK (4*r)+1
  let F := s.predicates.length+s.incidences.length
  let D := s.width*scheduledCap 1 r r N
  obtain ⟨hw,hl,hB,hK,_,_,hi,_,hm,_⟩ := producer_dimensions r N f hr hv
  obtain ⟨hlen,hf⟩ := scheduled_inner_factors r N f hr hv eta he axis color mask x
  exact prefix_budget s.width D (producerDegree r N f) (producerDimension r N f)
    (factorExponent s b) fs hw hl hK
    ((Nat.mul_le_mul_right D hlen).trans hi)
    (((Nat.mul_le_mul_right (factorExponent s b) hlen).trans hm).trans hB)
    (fun p hp => ⟨(hf p hp).1,(hf p hp).2.2⟩) k

theorem scheduled_outer_prefix (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis : Nat) (mask : Mask) (k : Nat) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let fs := (List.range s.colors).map fun color =>
      schemeClusterSum s (s.unpack eta) (s.unpack gamma) axis color (s.incidences.zip mask)
    len (product s.width (fs.take k)) ≤ prefixBudget (producerDimension r N f) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  let fs := (List.range s.colors).map fun color =>
    schemeClusterSum s (s.unpack eta) (s.unpack gamma) axis color (s.incidences.zip mask)
  let D := (s.predicates.length+s.incidences.length)*(s.width*scheduledCap 1 r r N)
  let b := 3*universalK (4*r)+1
  obtain ⟨hw,hl,hB,hK,_,_,_,ho,_,hm⟩ := producer_dimensions r N f hr hv
  obtain ⟨hlen,hf⟩ := scheduled_outer_factors r N f hr hv eta gamma he axis mask
  have hD : fs.length*D ≤ producerDegree r N f := by rw [show fs.length = s.colors from hlen]; exact ho
  have hmass : fs.length*colorExponent s b ≤ producerDimension r N f := by
    rw [show fs.length = s.colors from hlen]
    exact hm.trans hB
  exact prefix_budget s.width D (producerDegree r N f) (producerDimension r N f)
    (colorExponent s b) fs hw hl hK hD hmass
    (fun p hp => ⟨(hf p hp).1,(hf p hp).2.2⟩) k

#print axioms prefixBudget_pb
#print axioms prefix_budget
#print axioms scheduled_inner_prefix
#print axioms scheduled_outer_prefix
end GIR.Complexity.Mathematical.PolyTScheduledProducts
