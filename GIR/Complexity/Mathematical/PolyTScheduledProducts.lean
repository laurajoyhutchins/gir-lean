import GIR.Complexity.Polynomial.PolyTBoundedProduct
import GIR.Complexity.Mathematical.ProducerResources

/-! Scheduled product prefixes fit a fixed polynomial in the already
proved producer dimension. No new asymptotic estimate or physical
instruction is needed. This bounds values, not producer execution. -/
namespace GIR.Complexity.Mathematical.PolyTScheduledProducts
open Groundwork GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ProducerResources PolyTBoundedProduct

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
