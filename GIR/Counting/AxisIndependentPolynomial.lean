import GIR.Counting.CoefficientSum
import GIR.Algebra.OwnershipPartition
import GIR.Counting.DegreeAccounting

open GIR.Scheme

open GIR.Algebra

/-! All coordinate splits are representations of a single signed marked
reference. Its admitted degree budget makes ownership exhaustive. -/
namespace GIR.Counting
open GIR.RobustRetrieval MarkedExpansion ClusterEnumeration

private def termFold (ts : List LinearTerm) (x : Nat → Bool) (axis : Nat)
    (remote : Bool) (p : Poly) : Poly :=
  ts.foldl (fun acc t => if (t.degree[axis]! != 0) == remote && x t.varId then
    insertTerm t.degree t.coefficient acc else acc) p

private def fullFold (ts : List LinearTerm) (x : Nat → Bool) (p : Poly) : Poly :=
  ts.foldl (fun acc t => if x t.varId then insertTerm t.degree t.coefficient acc else acc) p

private theorem observe_split_fold (w : Exponent → Int) (ts : List LinearTerm)
    (x : Nat → Bool) (axis : Nat) (l r p : Poly)
    (h : observe w l + observe w r = observe w p) :
    observe w (termFold ts x axis false l) + observe w (termFold ts x axis true r) =
      observe w (fullFold ts x p) := by
  induction ts generalizing l r p with
  | nil => exact h
  | cons t ts ih =>
    simp only [termFold,fullFold,List.foldl_cons]
    change observe w (termFold ts x axis false _) + observe w (termFold ts x axis true _) =
      observe w (fullFold ts x _)
    apply ih
    by_cases hd : t.degree[axis]?.getD 0 = 0 <;> cases hx : x t.varId <;>
      simp [List.getElem!_eq_getElem?_getD,hd,hx,observe_insert] <;> omega

/-- The common decoder is independent of geographic splitting. -/
def commonMarkedDecoder (s : Scheme I H) (eta : H) (i : I) (x : Nat → Bool) : Poly :=
  fullFold (s.terms i) x (scalar s.width (s.adviceConstant eta i))

def commonMarkedUnsatisfied (s : Scheme I H) (eta : H) (i : I) (x : Nat → Bool) : Poly :=
  if s.positive i then add (scalar s.width 1) (neg (commonMarkedDecoder s eta i x))
  else commonMarkedDecoder s eta i x

def commonMarkedClause (s : Scheme I H) (eta : H) (row : Nat) (x : Nat → Bool) : Poly :=
  add (scalar s.width 1) (neg (product s.width
    ((rowIncidences s row).map fun i => commonMarkedUnsatisfied s eta i x)))

/-- The mathematical reference uses every signed incidence, without choosing
a coordinate or a local/remote representation. -/
def commonMarkedReference (s : Scheme I H) (eta : H) (x : Nat → Bool) : Poly :=
  product s.width ((List.range s.predicates.length).map fun row =>
    commonMarkedClause s eta row x)

theorem markedDecoder_equiv_common (s : Scheme I H) (eta : H) (axis : Nat)
    (i : I) (x : Nat → Bool) :
    PolyEq (markedDecoder s eta axis i x) (commonMarkedDecoder s eta i x) := by
  intro w
  unfold markedDecoder commonMarkedDecoder
  rw [observe_add]
  exact observe_split_fold w (s.terms i) x axis
    (scalar s.width (s.adviceConstant eta i)) (scalar s.width 0)
    (scalar s.width (s.adviceConstant eta i)) (by simp [observe_scalar])

private theorem markedUnsatisfied_equiv_common (s : Scheme I H) (eta : H)
    (a : Nat) (i : I) (x : Nat → Bool) :
    PolyEq (markedUnsatisfied s eta a i x) (commonMarkedUnsatisfied s eta i x) := by
  intro w
  cases hp : s.positive i <;>
    simp [markedUnsatisfied,commonMarkedUnsatisfied,hp,observe_add,observe_neg,
      markedDecoder_equiv_common s eta a i x w]

/-- Coordinate splitting preserves every coefficient of the common reference. -/
theorem markedReference_equiv_common (s : Scheme I H) (eta : H)
    (a : Nat) (x : Nat → Bool) :
    PolyEq (schemeMarkedReference s eta a x) (commonMarkedReference s eta x) := by
  intro w
  unfold schemeMarkedReference commonMarkedReference product
  apply observe_product_map_congr
  intro row _
  intro v
  unfold schemeMarkedClause commonMarkedClause
  simp only [observe_add,observe_neg,product]
  rw [observe_product_map_congr v (rowIncidences s row) _ _
    (fun i _ => markedUnsatisfied_equiv_common s eta a i x)]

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
    unfold commonMarkedDecoder fullFold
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

/-- Every assignment's complete signed owner sum equals evaluation of
the one common marked reference. -/
theorem markedReference_recover (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (eta : H) (x : Nat → Bool) :
    ((List.range s.width).map fun axis =>
      ownedSum cap axis (schemeMarkedReference s eta axis x)).sum =
        atOne (commonMarkedReference s eta x) :=
  sum_ownedSum_eq_atOne_of_polyEq (commonMarkedReference_degreeBounds s n cap f h eta 0 x)
    h.width_pos (polyEq_refl _) (fun a => schemeMarkedReference s eta a x)
    (fun a _ => markedReference_equiv_common s eta a x)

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

#print axioms markedDecoder_equiv_common
#print axioms markedReference_equiv_common
#print axioms commonMarkedReference_degreeBounds
#print axioms markedReference_recover
#print axioms countWithScheme_eq_sum_markedReferenceAtOne

end GIR.Counting
