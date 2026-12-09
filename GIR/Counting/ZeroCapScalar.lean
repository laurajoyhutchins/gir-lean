import GIR.Counting.ZeroCap
import GIR.Counting.PolynomialInterpretation

/-! The scalar-only zero-cap counter uses the common marked interpretation.
Only the admission/ownership and mask-enumeration boundaries are specific. -/
namespace GIR.Counting
open GIR.Scheme GIR.Algebra GIR.RobustRetrieval

theorem scalarContraction_eq_zeroCap (s : Scheme I H) (h : SchemeValid s n 0 f)
    (eta gamma : H) (m : Mask) (hm : m.length = s.incidences.length) :
    contractionWith scalarAlgebra s eta gamma 0 m = schemeContract s eta gamma 0 0 m := by
  rw [← contractionWith_scalar]
  have hd := schemeContractProduct_degreeBounds_of_valid s h eta gamma 0 m h.width_pos hm
  have hz := zeroCap_ownedSum h.width_pos (show DegreeBounds s.width 0 0 (weight m) _ from by
    simpa using hd)
  simpa [schemeContract_unfold, ownedSum] using hz.symm

/-- Scalar-only first-axis counter. Preserve the streamed advice traversal.
At cap zero there is exactly one selection, the all-false mask. -/
def countWithSchemeZeroCapScalar (s : Scheme I H) : Int :=
  countWithTraversal s [0]
    (fun f z => f (List.replicate s.incidences.length false) z)
    (fun eta gamma axis mask => contractionWith scalarAlgebra s eta gamma axis mask)

private theorem boundedMasks_zero (n : Nat) :
    boundedWeightMasks n 0 = [List.replicate n false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [boundedWeightMasks,ih,List.replicate_succ]

theorem countWithSchemeZeroCapScalar_eq (s : Scheme I H) (n : Nat)
    (f : GIR.CNF.Formula) (h : SchemeValid s n 0 f) :
    countWithSchemeZeroCapScalar s = countWithScheme s 0 := by
  rw [← countWithSchemeZeroCap_eq s n f h]
  unfold countWithSchemeZeroCapScalar countWithSchemeZeroCap countWithContraction countWithTraversal
  dsimp only
  simp only [List.foldl_cons,List.foldl_nil]
  apply congrArg (fun g : List Int → Int → Int => foldChoices g s.domains [] 0)
  funext etaFlat z
  apply congrArg (fun g : List Int → Int → Int => foldChoices g s.domains [] z)
  funext gammaFlat acc
  rw [foldMasks_eq_boundedWeightMasks_sum,boundedMasks_zero]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
  rw [scalarContraction_eq_zeroCap s h _ _ _ (by simp)]

#print axioms scalarContraction_eq_zeroCap
#print axioms countWithSchemeZeroCapScalar_eq

end GIR.Counting
