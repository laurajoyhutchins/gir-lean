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
theorem denseCounter_exact_subexponential (C : Nat) : DenseRunBound preparedCounter C := by
  obtain ⟨K,d,H,hH,hphysical⟩ := PolyTDenseTraversal.scheduled_dimensions_subexponential C
  obtain ⟨F,hF,hrun⟩ := PolyTDenseTraversal.preparedCounter_polynomial_in_dimensions
  obtain ⟨c,hc⟩ := hF
  obtain ⟨B,hB,hsize⟩ := preparationInput_size
  obtain ⟨b,hb⟩ := hB
  -- Bound the preparation input by a polynomial in the original leaf input.
  let K' := K*(b+2)^d
  let d' := b*d
  refine ⟨c*(K'+1)^c,d'*c,fun n => c*H n,sublinearExponent_mul c hH,?_⟩
  intro x hAdmitted
  obtain ⟨hv, ht⟩ := hAdmitted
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
  have hN : N ≤ C*(scheduleScale n)^4*n := ht.1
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
  have hrun' : preparedCounter.Runs (expected x) (F E) (F E) (models N f).length := by
    unfold expected
    rw [hresult]
    exact hr
  have hE : E ≤ K'*(size x+2)^d'*2^(H n) := by
    exact polynomial_input_envelope K d b (size x) (size y) (H n) E
      ((hsize x).trans (hb (size x))) le_rfl
  have hbound := (hc E).trans (polynomial_envelope K' d' c (size x) (H n) E hE)
  exact ⟨F E,F E,hrun',hbound,hbound⟩

/-- Complete concrete leaf run with uniform subexponential step and
all-reachable-state size bounds, including preparation and multiplicity. -/
theorem geographicLeaf_exact_subexponential (C : Nat) :
    ExactSubexponentialOn geographicLeaf (AdmittedTerminal C) id leafModelCount
      originalVariableCount leafInputBase :=
  leaf_exact_subexponential_of_dense_bound preparedCounter C (denseCounter_exact_subexponential C)

#print axioms occurrence_models_eq_modelCount
#print axioms denseCounter_exact_subexponential
#print axioms geographicLeaf_exact_subexponential
end GIR.Complexity.PolyTLeafRun
