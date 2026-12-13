import GIR.Complexity.Composition.ExecutionTraceWorkspace
import GIR.Complexity.Composition.PolyTConcreteLeafResources

/-! Alternative dense runtime proof: the existing bound supplies only
space and exact output. The exact transition count is derived from the
new structural injection and dimension bound. Preparation reuses its
local producer certificate. -/
namespace GIR.Complexity.PolyTLeafRun
open Groundwork GIR.Geography GIR.Counting GIR.SAT.Occurrence
open PolyTOccurrenceRun PolyTScheduledWidth ExecutionInjection

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The prepared counter's actual output is the reduced model count, and
its charge is bounded by the fixed polynomial of physical dimensions. -/
theorem concreteDenseRunBound_via_injection (C : Nat) : DenseRunBound preparedCounter C := by
  obtain ⟨K,d,H,hH,hphysical⟩ := PolyTDenseTraversal.scheduled_dimensions_subexponential C
  obtain ⟨F,hF,hrun⟩ := PolyTDenseTraversal.preparedCounter_polynomial_in_dimensions
  have hP : PB (fun E => denseCapacity E + F E) := denseCapacity_poly.add hF
  obtain ⟨c,hc⟩ := hP
  obtain ⟨B,hB,hsize⟩ := preparationInput_size
  obtain ⟨b,hb⟩ := hB
  -- Bound the preparation input by a polynomial in the original leaf input.
  let K' := K*(b+2)^d
  let d' := b*d
  refine ⟨c*(K'+1)^c,d'*c,fun n => c*H n,sublinearExponent_mul c hH,?_⟩
  intro x hAdmitted
  obtain ⟨hv,ht⟩ := hAdmitted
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
  have hcode : TraceCode preparedCounter (expected x) (denseCapacity E) := by
    unfold expected
    rw [hresult]
    exact concreteDense_dimensionCode _ E hdim
  obtain ⟨t,ht,hlen⟩ := traceCode_reaches hcode hrun'
  have ht' : t ≤ denseCapacity E + F E := by omega
  have hS' : F E ≤ denseCapacity E + F E := by omega
  exact ⟨t,F E,ht,ht'.trans hbound,hS'.trans hbound⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Complete concrete leaf run with uniform subexponential step and
all-reachable-state size bounds, including preparation and multiplicity. -/
theorem concreteLeaf_runs_via_injection (C : Nat) :
    ∃ K d : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ x : Input, validInput x.1.length x.2 = true → TerminalSize C x →
        ∃ T S : Nat, geographicLeaf.Runs x T S (models x.1.length x.2).length ∧
          T ≤ K*(size x+2)^d*2^(H x.1.length) ∧
          S ≤ K*(size x+2)^d*2^(H x.1.length) :=
  by
    obtain ⟨K,d,H,hH,hr⟩ := leaf_exact_subexponential_of_dense_bound preparedCounter C (concreteDenseRunBound_via_injection C)
    exact ⟨K,d,H,hH,fun x hv ht => hr x ⟨hv,ht⟩⟩

#print axioms occurrence_models_eq_modelCount
#print axioms concreteDenseRunBound_via_injection
#print axioms concreteLeaf_runs_via_injection
end GIR.Complexity.PolyTLeafRun
