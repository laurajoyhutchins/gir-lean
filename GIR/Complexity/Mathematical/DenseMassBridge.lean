import GIR.Algebra.DenseResources
import GIR.Counting.ResourceInterpretation
import GIR.Counting.OwnershipMassEnvelope
import GIR.Counting.DenseContract

/-! Reuse the reference mass bound for the actual dense factor producer. -/
namespace GIR.Algebra.OwnershipQuotient
open GIR.Counting GIR.Scheme GIR.RobustRetrieval

theorem refines_cell_fits (c a : Nat) (xs : Array Int) (p : Poly)
    (h : Refines c a xs p) (B i : Nat) (hb : coefficientMass p ≤ 2^B)
    (hi : i < cells c a) : (arrayRead xs i).natAbs < 2^(B+1) := by
  apply coefficient_fits xs i (B+1) (by rw [h.1]; exact hi)
  have hm := Nat.le_trans (refines_mass_le c a xs p h) hb
  have hp := Nat.two_pow_pos B
  rw [Nat.pow_succ]
  omega

/-- One sign bit, B+1 magnitude bits, with exact allocation bound. -/
theorem fixedCellStorage_le (D B M : Nat) (hD : D ≤ M) (hB : B ≤ M) :
    D*(B+2) ≤ M*(M+2) :=
  Nat.mul_le_mul hD (by omega)

/-- The actual dense cluster is covered by any admitted reference mass bound. -/
theorem clusterDense_mass_le (s : Scheme I H) (eta gamma : H) (axis cap color : Nat)
    (sel : List (I × Bool)) :
    arrayMass (schemeClusterDense s eta gamma axis cap color sel) ≤
      coefficientMass (schemeClusterSum s eta gamma axis color sel) :=
  refines_mass_le _ _ _ _ (schemeClusterDense_refines s eta gamma axis cap color sel)

/-- Both representations use the same complete-contraction mass majorant.
This is a final-value bound; local prefix mass and physical workspace remain
separate obligations. -/
theorem contractionDense_mass_le_summary (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (m : Mask) :
    arrayMass (contractionWith (denseArrayAlgebra cap axis) s eta gamma axis m) ≤
      contractionMassSummary s eta gamma axis m := by
  have h := contractionWith_related (sparse_denseArray_interpretation cap axis)
    s eta gamma axis m
  change Refines cap axis
    (contractionWith (denseArrayAlgebra cap axis) s eta gamma axis m)
    (contractionWith sparseAlgebra s eta gamma axis m) at h
  exact Nat.le_trans (refines_mass_le _ _ _ _ h) (by
    rw [contractionWith_sparse]
    exact contractionMassSummary_sound s eta gamma axis m)

/-- Interpret the same reference peak receipt as the actual dense array.
There is no independently metered dense construction. -/
theorem referencePeak_dense_interpretation (c a : Nat) :
    Interpretation (peakMassAlgebra sparseAlgebra coefficientMass) (denseArrayAlgebra c a)
      (fun p xs => Refines c a xs p.value) := by
  let h := sparse_denseArray_interpretation c a
  constructor
  · exact h.zero
  · intro w z; exact h.constant w z
  · intro e z p xs hp; exact h.insert e z p.value xs hp
  · intro p xs q ys hp hq; exact h.add p.value xs q.value ys hp hq
  · intro p xs hp; exact h.neg p.value xs hp
  · intro p xs q ys hp hq; exact h.mul p.value xs q.value ys hp hq

/-- The complete dense contraction inherits the same reference peak
envelope, without constructing another resource interpreter. -/
theorem contractionDense_mass_le_peak (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (m : Mask) :
    arrayMass (contractionWith (denseArrayAlgebra cap axis) s eta gamma axis m) ≤
      (contractionWith (peakMassAlgebra sparseAlgebra coefficientMass)
        s eta gamma axis m).peak := by
  have h := contractionWith_related (referencePeak_dense_interpretation cap axis)
    s eta gamma axis m
  exact Nat.le_trans (refines_mass_le _ _ _ _ h)
    (sparseContraction_peak_envelope s eta gamma axis m).1

/-- The exact dense multiplication's initial remaining-work reserve is
dominated by the very same parent receipt that bounds sparse prefixes.
The existing scatterRow_budget_step and scatterRows_budget_step preserve
this reserve at their respective loop boundaries. -/
theorem scatter_reference_peak_budget (c a : Nat) (xs ys : Array Int)
    (p q : MassReceipt Poly) (hp : Refines c a xs p.value)
    (hq : Refines c a ys q.value) :
    natSum (cells c a) (fun i => (arrayRead xs i).natAbs) *
      natSum (cells c a) (fun i => (arrayRead ys i).natAbs) ≤
      ((peakMassAlgebra sparseAlgebra coefficientMass).mul p q).peak := by
  have hx : arrayMass xs = natSum (cells c a) (fun i => (arrayRead xs i).natAbs) := by
    unfold arrayMass; rw [hp.1]
  have hy : arrayMass ys = natSum (cells c a) (fun i => (arrayRead ys i).natAbs) := by
    unfold arrayMass; rw [hq.1]
  rw [← hx, ← hy]
  exact Nat.le_trans (Nat.mul_le_mul (refines_mass_le _ _ _ _ hp)
    (refines_mass_le _ _ _ _ hq)) (Nat.le_max_right _ _)

#print axioms referencePeak_dense_interpretation
#print axioms contractionDense_mass_le_peak
#print axioms scatter_reference_peak_budget
#print axioms contractionDense_mass_le_summary
#print axioms refines_cell_fits
#print axioms fixedCellStorage_le
#print axioms clusterDense_mass_le
end GIR.Algebra.OwnershipQuotient
