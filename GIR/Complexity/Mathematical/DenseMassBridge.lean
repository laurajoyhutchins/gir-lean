import GIR.Algebra.DenseResources
import GIR.Counting.ResourceInterpretation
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

#print axioms contractionDense_mass_le_summary
#print axioms refines_cell_fits
#print axioms fixedCellStorage_le
#print axioms clusterDense_mass_le
end GIR.Algebra.OwnershipQuotient
