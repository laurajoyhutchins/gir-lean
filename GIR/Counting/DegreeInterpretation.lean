import GIR.Algebra.DegreeInterpretation
import GIR.Counting.PolynomialInterpretation

namespace GIR.Counting
open GIR.Algebra GIR.Scheme GIR.RobustRetrieval

/-- Interpret the exact same contraction as a sound degree summary.
This is an analysis of the existing traversal, not a cheaper admission test. -/
def contractionDegreeSummary (s : Scheme I H) (eta gamma : H)
    (axis : Nat) (selection : Mask) : DegreeSummary :=
  contractionWith (degreeAlgebra s.width axis) s eta gamma axis selection

theorem contractionDegreeSummary_sound (s : Scheme I H) (eta gamma : H)
    (axis : Nat) (selection : Mask) :
    DegreeSummary.sound s.width axis
      (product s.width ((List.range s.colors).map fun color =>
        schemeClusterSum s eta gamma axis color (s.incidences.zip selection)))
      (contractionDegreeSummary s eta gamma axis selection) := by
  rw [← contractionWith_sparse]
  exact contractionWith_related (sparse_degree_interpretation s.width axis) s eta gamma axis selection

/-- A sound, possibly incomplete, check of a required degree window.
Unknown never certifies a bound; empty satisfies every window. -/
def degreeSummaryCertifies (d : DegreeSummary) (hi lo : Nat) : Bool :=
  match d with
  | .empty => true
  | .window u l => u ≤ hi && lo ≤ l
  | .unknown => false

theorem degreeSummary_certifies_sound (w a hi lo : Nat) (p : Poly) (d : DegreeSummary)
    (hs : DegreeSummary.sound w a p d) (hc : degreeSummaryCertifies d hi lo = true) :
    DegreeBounds w a hi lo p := by
  cases d with
  | empty =>
    change p = [] at hs
    subst p
    exact degreeBounds_nil w a hi lo
  | window u l =>
    have h : u ≤ hi ∧ lo ≤ l := by simpa [degreeSummaryCertifies] using hc
    exact degreeBounds_mono hs h.1 h.2
  | unknown => simp [degreeSummaryCertifies] at hc

theorem contractionDegreeSummary_certifies (s : Scheme I H) (eta gamma : H)
    (axis : Nat) (selection : Mask) (hi lo : Nat)
    (hc : degreeSummaryCertifies (contractionDegreeSummary s eta gamma axis selection) hi lo = true) :
    DegreeBounds s.width axis hi lo
      (product s.width ((List.range s.colors).map fun color =>
        schemeClusterSum s eta gamma axis color (s.incidences.zip selection))) :=
  degreeSummary_certifies_sound _ _ _ _ _ _ (contractionDegreeSummary_sound s eta gamma axis selection) hc

/-- The summary can certify zero owned contribution before polynomial observation. -/
theorem schemeContract_eq_zero_of_degreeSummary (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : Mask) (hi : Nat) (ha : axis < s.width)
    (hc : degreeSummaryCertifies (contractionDegreeSummary s eta gamma axis selection) hi (cap+1) = true) :
    schemeContract s eta gamma axis cap selection = 0 := by
  have hd := contractionDegreeSummary_certifies s eta gamma axis selection hi (cap+1) hc
  unfold schemeContract
  dsimp only
  rw [contractionWith_sparse]
  rw [ownerFilter_eq_nil_of_axisDegree_gt_cap hd ha (by omega)]
  rfl

#print axioms contractionDegreeSummary_sound
#print axioms contractionDegreeSummary_certifies
#print axioms schemeContract_eq_zero_of_degreeSummary
end GIR.Counting
