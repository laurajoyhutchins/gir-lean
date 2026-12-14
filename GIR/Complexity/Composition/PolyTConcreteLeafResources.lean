import GIR.Complexity.Composition.PolyTScheduledResource
import GIR.Complexity.Asymptotics.PolynomialEnvelope
import GIR.Geography.Certification
import GIR.Counting.ModelCountEquality

/-! Discharge the resource and semantic premises of the concrete scheduled
leaf on admitted terminal inputs. No abstract computation is supplied. -/
namespace GIR.Complexity.PolyTLeafRun
open Groundwork GIR.Geography GIR.Counting GIR.SAT.Occurrence
open PolyTOccurrenceRun PolyTScheduledWidth
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- The independent reference count and the occurrence-model reference
are definitionally the same finite enumeration. -/
theorem occurrence_models_eq_modelCount (n : Nat) (f : GIR.CNF.Formula) :
    (models n f).length = GIR.CNF.modelCount n f := rfl

/-- The prepared counter's actual output is the reduced model count, and
its charge is bounded by the fixed polynomial of physical dimensions. -/
def denseExponentShape (C : Nat) (H G : Nat → Nat) : Prop :=
  ∃ m b : Nat,
    H = (fun n => PolyTDenseTraversal.preparedTimeDegree*PolyTDenseTraversal.dimensionExponent C m n) ∧
    G = (fun n => b*PolyTDenseTraversal.dimensionExponent C m n)

theorem denseCounter_exact_subexponential_profile_of (C : Nat)
    (wp : PolyTPreparationRun.PreparationBudget)
    (wr : EncodedSize.SizeBound PolyTDenseTraversal.radices)
    (wi : PolyTContractionRun.IncrementBound) :
    ExactSubexponentialTimeSpaceOnWith
      (fun H G =>
        H = (fun n => PolyTDenseTraversal.preparedTimeDegree *
          PolyTDenseTraversal.dimensionExponent C (PolyTDenseTraversal.dimensionBudgetPolynomial wp wr).degree n) ∧
        G = (fun n => (PolyTDenseTraversal.preparedSpacePolynomial wi).degree *
          PolyTDenseTraversal.dimensionExponent C (PolyTDenseTraversal.dimensionBudgetPolynomial wp wr).degree n))
      preparedCounter (AdmittedTerminal C) expected
      reducedLeafModelCount originalVariableCount leafInputBase := by
  obtain ⟨K,d,H,hH,hm,hphysical⟩ :=
    PolyTDenseTraversal.scheduled_dimensions_subexponential_profile_of C wp wr
  let F := PolyTDenseTraversal.preparedSpaceBound wi
  let wF := PolyTDenseTraversal.preparedSpacePolynomial wi
  let s := wF.degree
  let aS := wF.scale
  have hs := wF.le_separate
  have hrun := PolyTDenseTraversal.preparedCounter_polynomial_in_dimensions_split_of wi
  obtain ⟨B,hB,hsize⟩ := preparationInput_size
  obtain ⟨b,hb⟩ := hB
  -- Bound the preparation input by a polynomial in the original leaf input.
  let K' := K*(b+2)^d
  let d' := b*d
  let t := PolyTDenseTraversal.preparedTimeDegree
  let a := PolyTDenseTraversal.preparedTimeCoefficient
  let A := max (a*(K'+1)^t) (aS*(K'+1)^s)
  let D := d'*max t s
  refine ⟨A,D,fun n => t*H n,fun n => s*H n,
    sublinearExponent_mul t hH,sublinearExponent_mul s hH,
    ⟨by simpa only [hm,t],by simpa only [hm]⟩,?_⟩
  intro x hAdmitted
  obtain ⟨hv, hterminal⟩ := hAdmitted
  let y := preparationInput x
  let n := x.1.length
  let N := (reduce n x.2).n
  let f := (reduce n x.2).formula
  let r := rate x.1
  let p := scheduledPrepared 1 r r N f
  let cap := scheduledCap 1 r r N
  have hy : y = (x.1,List.replicate N (),f) := by
    unfold y preparationInput
    rw [reduced_eq]
  have hN : N ≤ C*(scheduleScale n)^4*n := hterminal.1
  have hgraph : validGraph N (f.map (List.map Prod.fst)) = true := reduced_validGraph n x.2 hv
  have hdims := hphysical y
    (by simpa [hy,n,PolyTPreparationRun.reducedVariableCount,
      PolyTPreparationRun.originalVariableCount] using hN)
    (by simpa [hy,PolyTPreparationRun.reducedVariableCount,
      PolyTPreparationRun.reducedFormula] using hgraph)
  have hresult : PolyTPreparationRun.expected y = (PolyTPreparationRun.encodePrepared p,cap) := by
    simp [PolyTPreparationRun.expected,hy,p,cap,r]
  have hkeys := PolyTAdviceConstant.scheduled_keys 1 r r N f
  have hparams : 0 < (1 : Nat) ∧ 2*1 < r ∧ 2 ≤ r := schedule_parameters_valid n
  have hvalid := scheduledPrepared_schemeValid 1 r r N f hparams.1 hparams.2.1 hparams.2.2 hgraph
  have hexact : (countWithScheme (preparedView p) cap).toNat = (models N f).length := by
    rw [occurrence_models_eq_modelCount]
    exact countWithScheme_toNat_eq_modelCount _ _ _ _ hvalid
  let E := K*(size y+2)^d*2^(H n)
  have hdim : PolyTDenseTraversal.PhysicalDimensions (PolyTPreparationRun.encodePrepared p,cap) E := by
    rw [hresult] at hdims
    simpa [E,hy,n,PolyTPreparationRun.originalVariableCount] using hdims
  have hr := hrun p cap E hkeys.1 hkeys.2 hdim
  rw [hexact] at hr
  have hrun' : preparedCounter.Runs (expected x) (PolyTDenseTraversal.preparedTimeBound E) (F E) (models N f).length := by
    unfold expected
    rw [hresult]
    exact hr
  have hE : E ≤ K'*(size x+2)^d'*2^(H n) := by
    exact polynomial_input_envelope K d b (size x) (size y) (H n) E
      ((hsize x).trans (hb (size x))) le_rfl
  have htime := (PolyTDenseTraversal.preparedTimeBound_le E).trans
    (polynomial_envelope_coeff K' d' a t (size x) (H n) E hE)
  have hspace := (hs E).trans (polynomial_envelope_coeff K' d' aS s (size x) (H n) E hE)
  have htD : d'*t ≤ D := Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
  have hsD : d'*s ≤ D := Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
  refine ⟨PolyTDenseTraversal.preparedTimeBound E,F E,hrun',?_,?_⟩
  · exact htime.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (show a*(K'+1)^t ≤ A from Nat.le_max_left _ _)
      (Nat.pow_le_pow_right (by omega) htD)))
  · exact hspace.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (show aS*(K'+1)^s ≤ A from Nat.le_max_right _ _)
      (Nat.pow_le_pow_right (by omega) hsD)))

theorem denseCounter_exact_subexponential_profile (C : Nat) :
    ExactSubexponentialTimeSpaceOnWith (denseExponentShape C)
      preparedCounter (AdmittedTerminal C) expected
      reducedLeafModelCount originalVariableCount leafInputBase := by
  obtain ⟨wp⟩ := PolyTPreparationRun.preparationBudget_nonempty
  obtain ⟨wr⟩ := EncodedSize.sizeBound_nonempty PolyTDenseTraversal.radices_poly
  obtain ⟨wi⟩ := PolyTContractionRun.incrementBound_nonempty
  obtain ⟨K,d,H,G,hH,hG,⟨ht,hs⟩,hr⟩ :=
    denseCounter_exact_subexponential_profile_of C wp wr wi
  exact ⟨K,d,H,G,hH,hG,⟨(PolyTDenseTraversal.dimensionBudgetPolynomial wp wr).degree,
    (PolyTDenseTraversal.preparedSpacePolynomial wi).degree,ht,hs⟩,hr⟩

theorem denseCounter_exact_subexponential_split (C : Nat) :
    ExactSubexponentialTimeSpaceOn preparedCounter (AdmittedTerminal C) expected
      reducedLeafModelCount originalVariableCount leafInputBase := by
  obtain ⟨K,d,H,G,hH,hG,_,hr⟩ := denseCounter_exact_subexponential_profile C
  exact ⟨K,d,H,G,hH,hG,hr⟩

/-- Compatibility interface: the same run with a common exponent. -/
theorem denseCounter_exact_subexponential (C : Nat) : DenseRunBound preparedCounter C := by
  obtain ⟨K,d,H,G,hH,hG,hr⟩ := denseCounter_exact_subexponential_split C
  refine ⟨K,d,fun n => max (H n) (G n),
    sublinearExponent_mono (fun n => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      (sublinearExponent_add hH hG),?_⟩
  intro x hx
  obtain ⟨T,S,run,hT,hS⟩ := hr x hx
  exact ⟨T,S,run,
    hT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))),
    hS.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)))⟩

/-- Complete concrete leaf run with uniform subexponential step and
all-reachable-state size bounds, including preparation and multiplicity. -/
theorem geographicLeaf_exact_subexponential (C : Nat) :
    ExactSubexponentialOn geographicLeaf (AdmittedTerminal C) id leafModelCount
      originalVariableCount leafInputBase :=
  leaf_exact_subexponential_of_dense_bound preparedCounter C (denseCounter_exact_subexponential C)

/-- Independent exponents for the same complete geographic leaf. -/
theorem geographicLeaf_exact_subexponential_split (C : Nat) :
    ExactSubexponentialTimeSpaceOn geographicLeaf (AdmittedTerminal C) id leafModelCount
      originalVariableCount leafInputBase :=
  leaf_exact_subexponential_of_dense_bound_split preparedCounter C
    (denseCounter_exact_subexponential_split C)

/-- The complete leaf, with the three exponent degrees tied to the
supplied producer certificates rather than existential selections. -/
theorem geographicLeaf_exact_subexponential_profile_of (C : Nat)
    (wp : PolyTPreparationRun.PreparationBudget)
    (wr : EncodedSize.SizeBound PolyTDenseTraversal.radices)
    (wi : PolyTContractionRun.IncrementBound) :
    ExactSubexponentialTimeSpaceOnWith
      (fun H G =>
        H = (fun n => max (PolyTHintKeys.keyExponent n)
          (PolyTDenseTraversal.preparedTimeDegree *
            PolyTDenseTraversal.dimensionExponent C (PolyTDenseTraversal.dimensionBudgetPolynomial wp wr).degree n)) ∧
        G = (fun n => max (wp.polynomial.degree*PolyTHintKeys.keyExponent n)
          ((PolyTDenseTraversal.preparedSpacePolynomial wi).degree *
            PolyTDenseTraversal.dimensionExponent C (PolyTDenseTraversal.dimensionBudgetPolynomial wp wr).degree n)))
      geographicLeaf (AdmittedTerminal C) id leafModelCount originalVariableCount leafInputBase := by
  obtain ⟨K,d,H,G,hH,hG,⟨Hd,Gd,⟨ht,hs⟩,hh,hg⟩,hr⟩ :=
    leaf_exact_subexponential_of_dense_bound_profile_of wp preparedCounter C _
      (denseCounter_exact_subexponential_profile_of C wp wr wi)
  exact ⟨K,d,H,G,hH,hG,⟨by rw [hh,ht],by rw [hg,hs]⟩,hr⟩

/-- Keep the actual maxima from preparation and dense contraction. -/
theorem geographicLeaf_exact_subexponential_profile (C : Nat) :
    ExactSubexponentialTimeSpaceOnWith (leafCompositionShape (denseExponentShape C))
      geographicLeaf (AdmittedTerminal C) id leafModelCount
      originalVariableCount leafInputBase :=
  leaf_exact_subexponential_of_dense_bound_profile preparedCounter C
    (denseExponentShape C) (denseCounter_exact_subexponential_profile C)

#print axioms denseCounter_exact_subexponential_profile
#print axioms geographicLeaf_exact_subexponential_profile
#print axioms occurrence_models_eq_modelCount
#print axioms denseCounter_exact_subexponential_split
#print axioms denseCounter_exact_subexponential
#print axioms geographicLeaf_exact_subexponential
#print axioms geographicLeaf_exact_subexponential_split
end GIR.Complexity.PolyTLeafRun
