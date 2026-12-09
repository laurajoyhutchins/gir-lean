import GIR.Counting.AxisIndependentPolynomial
import GIR.Scheme.FunctionalContract

/-! Decoder and polynomial admissibility views of SchemeValid. -/
open GIR.Algebra

namespace GIR.Counting
open GIR.Scheme GIR.RobustRetrieval MarkedExpansion ClusterEnumeration

/-- The unsplit marked decoder retains every term occurrence, coefficient and
geographic exponent. Its definition contains no distinguished axis. -/
def commonMarkedDecoder (s : Scheme I H) (eta : H) (i : I) (x : Nat → Bool) : Poly :=
  (s.terms i).foldl (fun acc t =>
    if x t.varId then insertTerm t.degree t.coefficient acc else acc)
    (scalar s.width (s.adviceConstant eta i))

theorem markedDecoder_equiv_common (s : Scheme I H) (eta : H)
    (axis : Nat) (i : I) (x : Nat → Bool) :
    PolyEq (markedDecoder s eta axis i x) (commonMarkedDecoder s eta i x) := by
  exact markedDecoder_full s eta axis i x

/-- Exact retrieval is a statement about the common decoder at genuine advice. -/
def ExactCommonDecode (s : Scheme I H) : Prop :=
  ∀ x : Nat → Bool, ∀ i ∈ s.incidences,
    atOne (commonMarkedDecoder s (s.advice x) i x) =
      (if x (s.edge i).2 then 1 else 0)

theorem exactCommonDecode_of_valid {s : Scheme I H}
    {n cap : Nat} {f : GIR.CNF.Formula} (h : SchemeValid s n cap f) :
    ExactCommonDecode s := by
  intro x i hi
  calc
    atOne (commonMarkedDecoder s (s.advice x) i x) =
        atOne (markedDecoder s (s.advice x) 0 i x) :=
      (atOne_congr_of_polyEq (markedDecoder_equiv_common s (s.advice x) 0 i x)).symm
    _ = (if x (s.edge i).2 then 1 else 0) := by
      rw [markedDecoder, add_atOne]
      exact h.exactDecode x i hi 0 h.width_pos

/-- Recover the old split-decoder equation from the semantic contract.
The identity holds even for out-of-range split axes, although the locality
and counting arguments still require a valid geographic axis. -/
theorem ExactCommonDecode.split_exact {s : Scheme I H} (h : ExactCommonDecode s)
    (x : Nat → Bool) (i : I) (hi : i ∈ s.incidences) (axis : Nat) :
    atOne (schemeLinearPart s (s.advice x) axis false i x) +
      atOne (schemeLinearPart s (s.advice x) axis true i x) =
      (if x (s.edge i).2 then 1 else 0) := by
  calc
    _ = atOne (markedDecoder s (s.advice x) axis i x) := by
      rw [markedDecoder, add_atOne]
    _ = atOne (commonMarkedDecoder s (s.advice x) i x) :=
      atOne_congr_of_polyEq (markedDecoder_equiv_common s (s.advice x) axis i x)
    _ = _ := h x i hi

/-- Equivalence of the original decoder obligation and its axis-free form.
Positive width is essential in the direction that selects a valid axis. -/
theorem exactCommonDecode_iff_split (s : Scheme I H) (hw : 0 < s.width) :
    ExactCommonDecode s ↔
      ∀ x : Nat → Bool, ∀ i ∈ s.incidences, ∀ axis < s.width,
        atOne (schemeLinearPart s (s.advice x) axis false i x) +
          atOne (schemeLinearPart s (s.advice x) axis true i x) =
          (if x (s.edge i).2 then 1 else 0) := by
  constructor
  · intro h x i hi axis _
    exact h.split_exact x i hi axis
  · intro h x i hi
    calc
      atOne (commonMarkedDecoder s (s.advice x) i x) =
          atOne (markedDecoder s (s.advice x) 0 i x) :=
        (atOne_congr_of_polyEq (markedDecoder_equiv_common s (s.advice x) 0 i x)).symm
      _ = _ := by
        rw [markedDecoder, add_atOne]
        exact h x i hi 0 hw

/-- Every stored occurrence, including repeated keys and zero coefficients,
has the correct width, satisfies the aggregate degree budget, and has an
eligible owner. This is deliberately a storage-level admissibility view. -/
def AdmissiblePolynomialSupport (width cap : Nat) (p : Poly) : Prop :=
  ∀ t ∈ p, t.1.length = width ∧ t.1.sum ≤ width * cap ∧
    ∃ axis, owner cap t.1 = some axis ∧ axis < width ∧ t.1[axis]! ≤ cap

theorem markedReference_admissibleSupport {s : Scheme I H}
    {n cap : Nat} {f : GIR.CNF.Formula} (h : SchemeValid s n cap f)
    (eta : H) (axis : Nat) (x : Nat → Bool) :
    AdmissiblePolynomialSupport s.width cap (schemeMarkedReference s eta axis x) := by
  have hd := markedReference_degreeBounds s n cap f h eta axis x
  intro t ht
  exact ⟨(hd t ht).1, (hd t ht).2.1, degreeBounds_owner_exists hd h.width_pos t ht⟩

#print axioms markedDecoder_equiv_common
#print axioms exactCommonDecode_of_valid
#print axioms ExactCommonDecode.split_exact
#print axioms exactCommonDecode_iff_split
#print axioms markedReference_admissibleSupport

end GIR.Counting
