import GIR.Counting.CoefficientSum
import GIR.Algebra.OwnershipPartition
import GIR.Counting.DegreeAccounting

open GIR.Scheme

open GIR.Algebra

/-! All coordinate splits are representations of a single signed marked
reference. Its admitted degree budget makes ownership exhaustive. -/
namespace GIR.Counting
open GIR.RobustRetrieval MarkedExpansion ClusterEnumeration

private theorem product_degree_map (w a : Nat) (xs : List α) (p : α → Poly)
    (hi : α → Nat) (h : ∀ t ∈ xs, DegreeBounds w a (hi t) 0 (p t)) :
    DegreeBounds w a (xs.map hi).sum 0 (product w (xs.map p)) := by
  simpa only [GIR.FiniteSums.sum_map_zero] using
    degreeBounds_product_map w a xs p hi (fun _ => 0) h

private theorem commonMarkedUnsatisfied_degree (s : Scheme I H) (eta : H) (a : Nat)
    (i : I) (x : Nat → Bool)
    (hw : ∀ t ∈ s.terms i, t.degree.length = s.width) :
    DegreeBounds s.width a (incidenceMaxTotalDegree s i) 0 (commonMarkedUnsatisfied s eta i x) := by
  have hd : DegreeBounds s.width a (incidenceMaxTotalDegree s i) 0
      (commonMarkedDecoder s eta i x) := by
    unfold commonMarkedDecoder
    apply GIR.foldl_preserves (DegreeBounds s.width a (incidenceMaxTotalDegree s i) 0) _ _ _
      (degreeBounds_mono (degreeBounds_scalar s.width a (s.adviceConstant eta i))
        (Nat.zero_le _) (Nat.le_refl _))
    intro p t ht hp
    split
    · exact storedExponentsSatisfy_insert _ _ _
        ⟨hw t ht, term_totalDegree_le_incidenceMaxTotalDegree s i t ht, fun _ => Nat.zero_le _⟩ hp
    · exact hp
  unfold commonMarkedUnsatisfied
  split
  · exact degreeBounds_add _ _
      (degreeBounds_mono (degreeBounds_scalar s.width a 1) (Nat.zero_le _) (Nat.le_refl _))
      (degreeBounds_neg _ hd)
  · exact hd

theorem commonMarkedReference_degreeBounds (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (eta : H) (a : Nat) (x : Nat → Bool) :
    DegreeBounds s.width a (s.width*cap) 0 (commonMarkedReference s eta x) := by
  let cost := fun row => ((rowIncidences s row).map (incidenceMaxTotalDegree s)).sum
  have hrow (row : Nat) :
      DegreeBounds s.width a (cost row) 0 (commonMarkedClause s eta row x) := by
    have hp := product_degree_map s.width a (rowIncidences s row)
      (fun i => commonMarkedUnsatisfied s eta i x) (incidenceMaxTotalDegree s)
      (fun i hi => commonMarkedUnsatisfied_degree s eta a i x
        (fun t ht => (h.markers i (List.mem_filter.mp hi).1 t ht).1))
    unfold commonMarkedClause
    exact degreeBounds_add _ _
      (degreeBounds_mono (degreeBounds_scalar s.width a 1) (Nat.zero_le _) (Nat.le_refl _))
      (degreeBounds_neg _ hp)
  have hp := product_degree_map s.width a (List.range s.predicates.length)
    (fun row => commonMarkedClause s eta row x) cost (fun row _ => hrow row)
  have he : ((List.range s.predicates.length).map cost).sum =
      (s.incidences.map (incidenceMaxTotalDegree s)).sum := by
    simpa [cost, rowIncidences] using GIR.FiniteSums.sum_partition s.incidences
      (List.range s.predicates.length) (fun i => some (s.edge i).1)
      (incidenceMaxTotalDegree s) List.nodup_range (fun i hi =>
        ⟨(s.edge i).1, List.mem_range.mpr (by
          rw [h.dimensions.2]
          exact (h.endpoints i hi).1), rfl⟩)
  exact degreeBounds_mono hp (by rw [he]; exact h.degreeBudget) (Nat.le_refl _)

/-- The common polynomial has exhaustive signed ownership. -/
theorem markedReference_recover (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (eta : H) (x : Nat → Bool) :
    ((List.range s.width).map fun axis =>
      ownedSum cap axis (commonMarkedReference s eta x)).sum =
        atOne (commonMarkedReference s eta x) :=
  sum_ownedCoefficients_eq_atOne_of_degreeBounds
    (commonMarkedReference_degreeBounds s n cap f h eta 0 x) h.width_pos

/-- The actual counter is the sum of evaluations of the common marked
reference with genuine advice. Only the Boolean evaluation bridge remains. -/
theorem countWithScheme_eq_sum_markedReferenceAtOne (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) :
    countWithScheme s cap = ((words s.variables.length).map fun w =>
      atOne (commonMarkedReference s (s.advice (wordAssignment s w)) (wordAssignment s w))).sum := by
  rw [countWithScheme_eq_sum_ownedMarkedCoefficients s n cap f h]
  congr 1
  apply List.map_congr_left
  intro w _
  exact markedReference_recover s n cap f h (s.advice (wordAssignment s w)) (wordAssignment s w)

#print axioms commonMarkedReference_degreeBounds
#print axioms markedReference_recover
#print axioms countWithScheme_eq_sum_markedReferenceAtOne

end GIR.Counting
