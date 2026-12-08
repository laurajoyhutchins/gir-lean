import GIR.Complexity.Representation.ScheduledBucketEnvelope

/-! Shared physical mass budget for the materialized batch list. The
collector has the exact reverse-cons traversal of SchemeBatches.batchesRev;
encoding and framing are supplied by the actual batch implementation.
This result does not charge the production or serialization of the batches. -/
namespace GIR.Complexity.Representation.BatchCoefficientMassBounds
open GIR.Counting GIR.Embedding GIR.RobustRetrieval

def collectRev (s : Scheme I H) (cap : Nat) (emit : H → H → Nat → Mask → β) : List β :=
  foldChoices (fun etaFlat acc =>
    (List.range s.width).foldl (fun acc axis =>
      foldChoices (fun gammaFlat acc =>
        foldMasks (fun mask acc => emit (s.unpack etaFlat) (s.unpack gammaFlat) axis mask :: acc)
          s.incidences.length cap [] acc) s.domains [] acc) acc) s.domains [] []

def collect (s : Scheme I H) (cap : Nat) (emit : H → H → Nat → Mask → β) : List β :=
  (collectRev s cap emit).reverse

theorem collect_charge (s : Scheme I H) (cap C : Nat)
    (emit : H → H → Nat → Mask → β) (cost : β → Nat)
    (h : ∀ eta ∈ adviceVectors s.domains, ∀ gamma ∈ adviceVectors s.domains,
      ∀ axis < s.width, ∀ mask,
        cost (emit (s.unpack eta) (s.unpack gamma) axis mask) ≤ C) :
    ((collect s cap emit).map cost).sum ≤
      ((s.domains.map List.length).prod)^2 * maskLeafCount s.incidences.length cap * s.width * C := by
  have hh := nestedCallback_growth s cap C ([] : List β)
    (fun eta gamma axis mask acc => emit eta gamma axis mask :: acc)
    (fun acc => (acc.map cost).sum) (by
      intro eta he gamma hg axis ha mask z
      have h' := h eta he gamma hg axis ha mask
      simp only [List.map_cons,List.sum_cons]
      omega)
  change ((collectRev s cap emit).map cost).sum ≤ _ at hh
  rw [adviceVectors_length_prod, maskVisits_eq_maskLeafCount] at hh
  unfold collect
  rw [List.map_reverse,List.sum_reverse]
  simpa [Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

/-- No batch-count premise: one emitted record per actual contraction. -/
theorem collect_length (s : Scheme I H) (cap : Nat) (emit : H → H → Nat → Mask → β) :
    (collect s cap emit).length ≤
      ((s.domains.map List.length).prod)^2 * maskLeafCount s.incidences.length cap * s.width := by
  have h := collect_charge s cap 1 emit (fun _ => 1) (by simp)
  have hs (xs : List β) : (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih,Nat.add_comm]
  simpa only [hs,Nat.mul_one] using h

/-- The sum of all physical batch masses (including unowned terms) satisfies
exactly the same concrete envelope as the source bucket values. The only
representation premise is that each emitted batch has the mass of its
actual contraction polynomial, not the absolute signed readout. -/
theorem scheduled_collect_mass (a b g n : Nat) (f : Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (emit : Hints → Hints → Nat → Mask → β) (mass : β → Nat)
    (h : ∀ eta gamma axis mask,
      let s := preparedView (scheduledPrepared a b g n f)
      mass (emit eta gamma axis mask) = coefficientMass (contractPoly s eta gamma axis mask)) :
    ((collect (preparedView (scheduledPrepared a b g n f)) (scheduledCap a b g n) emit).map mass).sum ≤
      2^(scheduledBucketExponent a b g n f) := by
  let s := preparedView (scheduledPrepared a b g n f)
  let cap := scheduledCap a b g n
  have hc := collect_charge s cap (contractionMassBudget s (2^(4*universalK (4*b)+1))) emit mass (by
    intro eta he gamma hgamma axis ha mask
    rw [h]
    exact scheduled_contract_polynomial_mass a b g n f hg hv eta gamma he axis mask)
  apply Nat.le_trans hc
  unfold scheduledBucketExponent
  exact product_exponent _ _ _ _ _ _ _ _ (le_two_pow_upperExponent _)
    (le_two_pow_upperExponent _) (le_two_pow_upperExponent _) (scheduled_contraction_exponent a b g n f)

#print axioms collect_charge
#print axioms collect_length
#print axioms scheduled_collect_mass
end GIR.Complexity.Representation.BatchCoefficientMassBounds
