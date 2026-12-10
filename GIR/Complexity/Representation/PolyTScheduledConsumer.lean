import GIR.Complexity.Representation.PolyTBatchConsumer
import GIR.Complexity.Parameters.ScheduledSupport
import GIR.Complexity.Enumeration.BatchTraversal
import GIR.Complexity.Representation.BatchCoefficientMassBounds
import GIR.Counting.ModelCountEquality
import GIR.Geography.Certification

/-! Bind the typed consumer to the real geographic batch collector.
This is a functional boundary theorem, not a certificate of producer
construction cost. The typed input is the same ordered polynomials,
with no precomputed ownership flags. -/
namespace GIR.Complexity.PolyTScheduledConsumer

open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open Groundwork ScheduledBatchVolume PolyTBatchConsumer
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

def typedBatches (s : Scheme I H) (cap : Nat) : List PolyTBatchConsumer.Batch :=
  BatchMassEnvelope.collect s cap (fun eta gamma axis mask =>
    (axis, GIR.Complexity.contractPoly s eta gamma axis mask))

theorem typedBatches_value (s : Scheme I H) (cap : Nat) :
    ((typedBatches s cap).map (fun b =>
      ((b.2.filter fun t => owner cap t.1 == some b.1).map Prod.snd).sum)).sum =
      countWithScheme s cap := by
  unfold typedBatches BatchMassEnvelope.collect
  rw [List.map_reverse,List.sum_reverse]
  exact BatchMassEnvelope.collectedRev_values s cap _ _ (fun eta gamma axis mask => rfl)

def scheduledInput (a b g n : Nat) (f : GIR.CNF.Formula) : PolyTBatchConsumer.Input :=
  (scheduledCap a b g n,
    typedBatches (preparedView (scheduledPrepared a b g n f)) (scheduledCap a b g n), ⟨0,0⟩)

/-- Reuse the existing geographic correctness theorem at the semantic
consumer boundary, rather than importing any physical consumer proof. -/
theorem scheduled_consume_value (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let p := scheduledInput a b g n f
    (consume p.1 p.2.1 p.2.2).value = (GIR.CNF.modelCount n f : Int) := by
  dsimp only [scheduledInput]
  rw [consume_value,typedBatches_value]
  simp only [SignedTotals.value, Int.ofNat_zero, Int.sub_zero, Int.zero_add]
  exact countWithScheme_eq_modelCount _ n _ f (scheduled_scheme_valid a b g n f ha hab hg hv)

theorem scheduled_consume_exact (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let p := scheduledInput a b g n f
    finalize (consume p.1 p.2.1 p.2.2) = GIR.CNF.modelCount n f := by
  let p := scheduledInput a b g n f
  have hv' : (consume p.1 p.2.1 p.2.2).value = (GIR.CNF.modelCount n f : Int) :=
    scheduled_consume_value a b g n f ha hab hg hv
  have hn : 0 ≤ (consume p.1 p.2.1 p.2.2).value := by rw [hv']; omega
  have he := (finalize_exact (consume p.1 p.2.1 p.2.2) hn).trans hv'
  change finalize (consume p.1 p.2.1 p.2.2) = GIR.CNF.modelCount n f
  omega

#print axioms typedBatches_value
#print axioms scheduled_consume_value
#print axioms scheduled_consume_exact
/-! Direct typed size accounting: no legacy record widths or framing. -/
private theorem size_le_of_le_pow (x k : Nat) (h : x ≤ 2^k) :
    Nat.size x ≤ k+1 := by
  rw [Nat.size_le,Nat.pow_succ]
  have hp := Nat.two_pow_pos k
  omega

private theorem list_len_le {α : Type} [Enc α] (xs : List α) (B : Nat)
    (h : ∀ x ∈ xs, len x ≤ B) :
    len xs ≤ xs.length*(B+2)+2 := by
  induction xs with
  | nil => rw [len_nil]; simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [len_cons,List.length_cons,Nat.succ_mul]
    omega

/-- W coordinates, H bits per coordinate, B bits per coefficient,
S support entries and J batches. -/
def termLenBound (W H B : Nat) : Nat := W*(3*H+4)+3*B+9
def batchLenBound (W H B S : Nat) : Nat := len W+S*(termLenBound W H B+2)+4
def inputLenBound (C W H B S J : Nat) : Nat := 3*C+J*(batchLenBound W H B S+2)+14

private theorem term_len_le (W H B : Nat) (t : Exponent × Int)
    (hw : t.1.length ≤ W) (hh : ∀ x ∈ t.1, Nat.size x ≤ H)
    (hb : Nat.size t.2.natAbs ≤ B) :
    len t ≤ termLenBound W H B := by
  have he := list_len_le t.1 (3*H+2) (by
    intro x hx
    rw [len_nat]
    have h := hh x hx
    omega)
  have hp := Nat.mul_le_mul_right (3*H+4) hw
  rcases t with ⟨e,c⟩
  rw [len_pair,len_int]
  unfold termLenBound
  dsimp only at he hb hp
  omega

theorem batch_len_le (W H B S : Nat) (b : PolyTBatchConsumer.Batch)
    (ha : b.1 < W) (hs : b.2.length ≤ S)
    (ht : ∀ t ∈ b.2, t.1.length ≤ W ∧
      (∀ x ∈ t.1, Nat.size x ≤ H) ∧ Nat.size t.2.natAbs ≤ B) :
    len b ≤ batchLenBound W H B S := by
  have hp := list_len_le b.2 (termLenBound W H B) (by
    intro t h
    exact term_len_le W H B t (ht t h).1 (ht t h).2.1 (ht t h).2.2)
  have hm := Nat.mul_le_mul_right (termLenBound W H B+2) hs
  have ha' := len_nat_mono (Nat.le_of_lt ha)
  rcases b with ⟨axis,p⟩
  rw [len_pair]
  unfold batchLenBound
  dsimp only at hp hm ha'
  omega

private theorem scheduled_batch_len (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    ∀ v ∈ typedBatches s (scheduledCap a b g n),
      len v ≤ batchLenBound s.width (coordinateWidth a b g n f)
        (scheduledBucketExponent a b g n f+1) (supportBound a b g n f) := by
  let s := preparedView (scheduledPrepared a b g n f)
  let cap := scheduledCap a b g n
  have hs := scheduled_scheme_valid a b g n f ha hab hg hv
  have hB : scheduledContractionExponent a b g n f ≤ scheduledBucketExponent a b g n f := by
    unfold scheduledBucketExponent
    dsimp only
    omega
  change ∀ v ∈ typedBatches s cap, _
  unfold typedBatches BatchMassEnvelope.collect BatchMassEnvelope.collectRev
  apply BatchTraversal.traversal_all s cap (fun eta gamma axis mask =>
    (axis, GIR.Complexity.contractPoly s eta gamma axis mask))
  intro eta heta gamma hgamma axis haxis mask hmask
  let p := GIR.Complexity.contractPoly s (s.unpack eta) (s.unpack gamma) axis mask
  have hsupport : KeysWithin (BoundedKey s.width (s.width*cap)) p ∧
      (keys p).Nodup ∧ p.length ≤ (s.width*cap+1)^s.width :=
    scheme_contract_physical_support s n cap f hs _ _ axis mask haxis hmask
  have hp := scheduled_contract_polynomial_mass a b g n f hg hv eta gamma heta axis mask
  have hmass : coefficientMass p ≤ 2^(scheduledBucketExponent a b g n f) :=
    (hp.trans (scheduled_contraction_exponent a b g n f)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hB)
  apply batch_len_le _ _ _ _ (axis,p) haxis hsupport.2.2
  intro t ht
  have hk := hsupport.1 t.1 (List.mem_map.mpr ⟨t,ht,rfl⟩)
  refine ⟨Nat.le_of_eq hk.1,?_,?_⟩
  · intro x hx
    exact size_le_of_le_pow x _ ((hk.2 x hx).trans (le_two_pow_upperExponent (s.width*cap)))
  · exact size_le_of_le_pow _ _ ((storedCoefficient_le_mass p t.1 t.2 ht).trans hmass)

theorem scheduledInput_len (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    len (scheduledInput a b g n f) ≤
      inputLenBound (upperExponent (scheduledCap a b g n)+1)
        (preparedView (scheduledPrepared a b g n f)).width
        (coordinateWidth a b g n f) (scheduledBucketExponent a b g n f+1)
        (supportBound a b g n f) (batchCount a b g n f) := by
  let s := preparedView (scheduledPrepared a b g n f)
  let cap := scheduledCap a b g n
  let U := batchLenBound s.width (coordinateWidth a b g n f)
    (scheduledBucketExponent a b g n f+1) (supportBound a b g n f)
  have hl := list_len_le (typedBatches s cap) U
    (scheduled_batch_len a b g n f ha hab hg hv)
  have hj : (typedBatches s cap).length ≤ batchCount a b g n f :=
    BatchMassEnvelope.collect_length s cap _
  have hm := Nat.mul_le_mul_right (U+2) hj
  have hc := size_le_of_le_pow cap _ (le_two_pow_upperExponent cap)
  have hz : len (⟨0,0⟩ : SignedTotals) = 6 := by decide
  change len (cap,(typedBatches s cap, (⟨0,0⟩ : SignedTotals))) ≤
    inputLenBound (upperExponent cap+1) s.width (coordinateWidth a b g n f)
      (scheduledBucketExponent a b g n f+1) (supportBound a b g n f) (batchCount a b g n f)
  rw [len_pair,len_pair,len_nat,hz]
  unfold inputLenBound
  change _ ≤ 3*(upperExponent cap+1)+batchCount a b g n f*(U+2)+14
  omega

#print axioms batch_len_le
#print axioms scheduledInput_len

/-- A single compiler-supplied fragment computes the exact count for
every admitted scheduled typed input, with a fixed polynomial time bound
in the existing mathematical dimensions. This is the replacement for
the preloaded serialized-stream consumer certificate, not a claim that
the input has been produced from raw CNF within that time. -/
theorem scheduled_consumer_execution :
    ∃ (P : Groundwork.TM.Fr) (c : Nat),
      ∀ a b g n (f : GIR.CNF.Formula),
        0 < a → 2*a < b → 2 ≤ g →
        validGraph n (f.map (List.map Prod.fst)) = true →
        let x := scheduledInput a b g n f
        let L := inputLenBound (upperExponent (scheduledCap a b g n)+1)
          (preparedView (scheduledPrepared a b g n f)).width
          (coordinateWidth a b g n f) (scheduledBucketExponent a b g n f+1)
          (supportBound a b g n f) (batchCount a b g n f)
        ∀ M A B N : List Groundwork.Sym,
          P.Within (Groundwork.TM.st (wd x ++ M) A B N) (c*(L+1)^c)
            (Groundwork.TM.st (wd (GIR.CNF.modelCount n f) ++ M) A B N) := by
  obtain ⟨P,c,hP,_⟩ := PolyTBatchConsumer.count_poly
  refine ⟨P,c,?_⟩
  intro a b g n f ha hab hg hv
  dsimp only
  intro M A B N
  have h := hP (scheduledInput a b g n f) M A B N
  have he := scheduled_consume_exact a b g n f ha hab hg hv
  dsimp only at he
  rw [he] at h
  have hL := scheduledInput_len a b g n f ha hab hg hv
  obtain ⟨steps,ht,hr⟩ := h
  exact ⟨steps, ht.trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hL 1) c)), hr⟩

#print axioms scheduled_consumer_execution

end GIR.Complexity.PolyTScheduledConsumer
