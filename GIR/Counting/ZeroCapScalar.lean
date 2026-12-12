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

/-- Direct scalar refinement: the zero-cap mask is unique and all later
axes are identity steps. No intermediate sparse zero-cap counter is needed. -/
theorem countWithSchemeZeroCapScalar_eq (s : Scheme I H) (n : Nat)
    (f : GIR.CNF.Formula) (h : SchemeValid s n 0 f) :
    countWithSchemeZeroCapScalar s = countWithScheme s 0 := by
  unfold countWithSchemeZeroCapScalar countWithScheme countWithContraction countWithTraversal
  dsimp only
  simp only [List.foldl_cons,List.foldl_nil,foldMasks_zero,List.reverse_nil,List.nil_append]
  apply congrArg (fun g : List Int → Int → Int => foldChoices g s.domains [] 0)
  funext etaFlat z
  let step := fun axis sum => foldChoices (fun gammaFlat sum =>
    sum + schemeContract s (s.unpack etaFlat) (s.unpack gammaFlat) axis 0
      (List.replicate s.incidences.length false)) s.domains [] sum
  have hzero (axis : Nat) (ha : axis < s.width) (hp : 0 < axis) (a : Int) :
      step axis a = a := by
    apply foldChoices_id
    intro gammaFlat b
    rw [schemeContract_zero_cap_later_axis s h _ _ _ _ ha hp (by simp), Int.add_zero]
  have hstep : foldChoices (fun gammaFlat sum =>
      sum + contractionWith scalarAlgebra s (s.unpack etaFlat) (s.unpack gammaFlat) 0
        (List.replicate s.incidences.length false)) s.domains [] z = step 0 z := by
    unfold step
    apply congrArg (fun g : List Int → Int → Int => foldChoices g s.domains [] z)
    funext gammaFlat a
    rw [scalarContraction_eq_zeroCap s h _ _ _ (by simp)]
  rw [hstep]
  have hw := h.width_pos
  have hf (w : Nat) (h : w < s.width) :
      (List.range (w+1)).foldl (fun acc a => step a acc) z = step 0 z := by
    induction w with
    | zero => rfl
    | succ w ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      exact hzero (w+1) h (by omega) _
  cases he : s.width with
  | zero => omega
  | succ w => exact (hf w (by omega)).symm

#print axioms scalarContraction_eq_zeroCap
#print axioms countWithSchemeZeroCapScalar_eq

end GIR.Counting
