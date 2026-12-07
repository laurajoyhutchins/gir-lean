import GIR.Algebra.DegreeSupport
import GIR.Scheme.Executable

/-! Degree bounds for the executable split linear decoder. -/
namespace GIR.Counting

/-- The same incidence budget appearing in the scheme's admission contract. -/
def incidenceDegreeBudget (s : Scheme I H) (i : I) : Nat :=
  ((s.terms i).map fun t => t.degree.sum).foldl max 0

private theorem foldl_max_ge (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left a x) (ih (max a x))

private theorem foldl_max_mem (xs : List Nat) (a v : Nat) (hv : v ∈ xs) :
    v ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Nat.le_trans (Nat.le_max_right a v) (foldl_max_ge xs _)
    · exact ih (max a x) hv

theorem incidenceDegreeBudget_le (s : Scheme I H) (i : I) (t : LinearTerm)
    (ht : t ∈ s.terms i) : t.degree.sum ≤ incidenceDegreeBudget s i :=
  foldl_max_mem _ _ _ (List.mem_map.mpr ⟨t,ht,rfl⟩)

/-- Every remote term contributes at least one degree on the chosen axis.
The split implementation tests nonzero markers, so this lower bound does
not need binary marker faithfulness; exact equality to one is stronger. -/
theorem schemeLinearPart_degreeWindow (s : Scheme I H) (eta : H) (axis : Nat)
    (remote : Bool) (i : I) (x : Nat → Bool)
    (hw : ∀ t ∈ s.terms i, t.degree.length = s.width) :
    DegreeWindow s.width axis (incidenceDegreeBudget s i) (if remote then 1 else 0)
      (schemeLinearPart s eta axis remote i x) := by
  let hi := incidenceDegreeBudget s i
  let lo : Nat := if remote then 1 else 0
  have hterms : ∀ t ∈ s.terms i, t.degree.length = s.width ∧ t.degree.sum ≤ hi :=
    fun t ht => ⟨hw t ht,incidenceDegreeBudget_le s i t ht⟩
  have aux (ts : List LinearTerm) (acc : Poly)
      (ht : ∀ t ∈ ts, t.degree.length = s.width ∧ t.degree.sum ≤ hi)
      (ha : DegreeWindow s.width axis hi lo acc) :
      DegreeWindow s.width axis hi lo (ts.foldl (fun acc t =>
        if (t.degree[axis]! != 0) == remote && x t.varId then
          insertTerm t.degree t.coefficient acc else acc) acc) := by
    induction ts generalizing acc with
    | nil => exact ha
    | cons t ts ih =>
      simp only [List.foldl_cons]
      apply ih _ (fun v hv => ht v (by simp [hv]))
      split
      · rename_i h
        have hb := ht t (by simp)
        apply supported_insert _ _ _ _ ha
        refine ⟨hb.1,hb.2,?_⟩
        intro _
        cases hr : remote
        · simp [lo,hr]
        · have hn : t.degree[axis]! ≠ 0 := by simpa [hr] using (Bool.and_eq_true_iff.mp h).1
          simp only [lo,hr,ite_true]; exact Nat.one_le_iff_ne_zero.mpr hn
      · exact ha
  unfold schemeLinearPart
  dsimp only
  apply aux _ _ hterms
  cases hr : remote
  · simpa [lo,hr] using degreeWindow_mono (degreeWindow_scalar s.width axis (s.adviceConstant eta i)) (Nat.zero_le hi) (Nat.le_refl 0)
  · simpa [scalar,insertTerm,hr,lo] using degreeWindow_nil s.width axis hi 1

#print axioms incidenceDegreeBudget_le
#print axioms schemeLinearPart_degreeWindow

end GIR.Counting
