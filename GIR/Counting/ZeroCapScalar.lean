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
  unfold schemeContract
  dsimp only
  have hf : (product s.width ((List.range s.colors).map fun color =>
      schemeClusterSum s eta gamma 0 color (s.incidences.zip m))).filter
        (fun (e,_) => owner 0 e == some 0) =
      product s.width ((List.range s.colors).map fun color =>
        schemeClusterSum s eta gamma 0 color (s.incidences.zip m)) := by
    apply List.filter_eq_self.mpr
    intro t ht
    have hb := hd t ht
    simp [zero_degree_owner t.1 (by simpa [hb.1] using h.width_pos)
      (by simpa using hb.2.1)]
  rw [hf]
  rfl

/-- Scalar-only first-axis counter. Preserve the streamed advice traversal.
At cap zero there is exactly one selection, the all-false mask. -/
def countWithSchemeZeroCapScalar (s : Scheme I H) : Int :=
  foldChoices (fun etaFlat sum =>
    foldChoices (fun gammaFlat sum =>
      sum + contractionWith scalarAlgebra s (s.unpack etaFlat) (s.unpack gammaFlat) 0
        (List.replicate s.incidences.length false)) s.domains [] sum)
    s.domains [] 0

private theorem boundedMasks_zero (n : Nat) :
    boundedWeightMasks n 0 = [List.replicate n false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [boundedWeightMasks,ih,List.replicate_succ]

theorem countWithSchemeZeroCapScalar_eq (s : Scheme I H) (n : Nat)
    (f : GIR.CNF.Formula) (h : SchemeValid s n 0 f) :
    countWithSchemeZeroCapScalar s = countWithScheme s 0 := by
  rw [← countWithSchemeZeroCap_eq s n f h]
  unfold countWithSchemeZeroCapScalar countWithSchemeZeroCap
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
