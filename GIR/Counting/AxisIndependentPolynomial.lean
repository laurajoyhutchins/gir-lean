import GIR.Counting.CoefficientSum
import GIR.Algebra.OwnershipPartition
import GIR.Counting.DegreeAccounting
import GIR.Scheme.FunctionalContract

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

/-- The unsplit marked decoder uses the same signed term fold on every axis. -/
def commonMarkedDecoder (s : Scheme I H) (eta : H) (i : I) (x : Nat → Bool) : Poly :=
  fullFold (s.terms i) x (scalar s.width (s.adviceConstant eta i))

theorem markedDecoder_equiv_common (s : Scheme I H) (eta : H) (axis : Nat) (i : I) (x : Nat → Bool) :
    PolyEq (markedDecoder s eta axis i x)
      (commonMarkedDecoder s eta i x) := by
  intro w
  unfold markedDecoder
  rw [observe_add]
  exact observe_split_fold w (s.terms i) x axis
    (scalar s.width (s.adviceConstant eta i)) (scalar s.width 0)
    (scalar s.width (s.adviceConstant eta i)) (by simp [observe_scalar])

theorem markedDecoder_axis_independent (s : Scheme I H) (eta : H)
    (a b : Nat) (i : I) (x : Nat → Bool) :
    PolyEq (markedDecoder s eta a i x) (markedDecoder s eta b i x) :=
  polyEq_trans (markedDecoder_equiv_common s eta a i x) (polyEq_symm (markedDecoder_equiv_common s eta b i x))

private theorem markedUnsatisfied_axis_independent (s : Scheme I H) (eta : H)
    (a b : Nat) (i : I) (x : Nat → Bool) :
    PolyEq (markedUnsatisfied s eta a i x) (markedUnsatisfied s eta b i x) := by
  intro w
  have he := markedDecoder_axis_independent s eta a b i x w
  cases hp : s.positive i <;> simp [markedUnsatisfied,hp,observe_add,observe_neg,he]

/-- Coordinate splits preserve every coefficient, not just evaluation at one. -/
theorem markedReference_equiv_of_axis (s : Scheme I H) (eta : H)
    (a b : Nat) (x : Nat → Bool) :
    PolyEq (schemeMarkedReference s eta a x) (schemeMarkedReference s eta b x) := by
  intro w
  unfold schemeMarkedReference product
  apply observe_product_map_congr
  intro row _
  intro v
  unfold schemeMarkedClause
  simp only [observe_add,observe_neg,product]
  rw [observe_product_map_congr v (rowIncidences s row) _ _
    (fun i _ => markedUnsatisfied_axis_independent s eta a b i x)]

private theorem product_degree_map (w a : Nat) (xs : List α) (p : α → Poly)
    (hi : α → Nat) (h : ∀ t ∈ xs, DegreeBounds w a (hi t) 0 (p t)) :
    DegreeBounds w a (xs.map hi).sum 0 (product w (xs.map p)) := by
  let fs := xs.map fun t => (p t,hi t,(0 : Nat))
  have hf : ∀ t ∈ fs, DegreeBounds w a t.2.1 t.2.2 t.1 := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact h v hv
  have hz : (xs.map (fun _ => (0 : Nat))).sum = 0 := by induction xs <;> simp_all
  simpa [fs,List.map_map,Function.comp_def,hz] using degreeBounds_product w a fs hf

private theorem markedUnsatisfied_degree (s : Scheme I H) (eta : H) (a : Nat)
    (i : I) (x : Nat → Bool)
    (hw : ∀ t ∈ s.terms i, t.degree.length = s.width) :
    DegreeBounds s.width a (incidenceMaxTotalDegree s i) 0 (markedUnsatisfied s eta a i x) := by
  have hl := schemeLinearPart_degreeBounds s eta a false i x hw
  have hr := degreeBounds_mono (schemeLinearPart_degreeBounds s eta a true i x hw)
    (Nat.le_refl _) (Nat.zero_le _)
  have hd : DegreeBounds s.width a (incidenceMaxTotalDegree s i) 0 (markedDecoder s eta a i x) :=
    degreeBounds_add _ _ hl hr
  unfold markedUnsatisfied
  split
  · exact degreeBounds_add _ _
      (degreeBounds_mono (degreeBounds_scalar s.width a 1) (Nat.zero_le _) (Nat.le_refl _))
      (degreeBounds_neg _ hd)
  · exact hd

private theorem sum_flatMap_nat (xs : List α) (ys : α → List β) (v : β → Nat) :
    ((xs.flatMap ys).map v).sum = (xs.map fun x => ((ys x).map v).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

theorem markedReference_degreeBounds (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (eta : H) (a : Nat) (x : Nat → Bool) :
    DegreeBounds s.width a (s.width*cap) 0 (schemeMarkedReference s eta a x) := by
  let cost := fun row => ((rowIncidences s row).map (incidenceMaxTotalDegree s)).sum
  have hrow (row : Nat) :
      DegreeBounds s.width a (cost row) 0 (schemeMarkedClause s eta a row x) := by
    have hp := product_degree_map s.width a (rowIncidences s row)
      (fun i => markedUnsatisfied s eta a i x) (incidenceMaxTotalDegree s)
      (fun i hi => markedUnsatisfied_degree s eta a i x
        (fun t ht => (h.wellFormedGeographicExponent i (List.mem_filter.mp hi).1 t ht).1))
    unfold schemeMarkedClause
    exact degreeBounds_add _ _
      (degreeBounds_mono (degreeBounds_scalar s.width a 1) (Nat.zero_le _) (Nat.le_refl _))
      (degreeBounds_neg _ hp)
  have hp := product_degree_map s.width a (List.range s.predicates.length)
    (fun row => schemeMarkedClause s eta a row x) cost (fun row _ => hrow row)
  have hperm := groupByKey_perm_of_coverage (fun i => (s.edge i).1) (List.range s.predicates.length)
    s.incidences List.nodup_range (fun i hi => List.mem_range.mpr (by
      rw [h.dimensions.2]
      exact (h.endpoints i hi).1))
  have he : ((List.range s.predicates.length).map cost).sum =
      (s.incidences.map (incidenceMaxTotalDegree s)).sum := by
    unfold cost rowIncidences
    rw [← sum_flatMap_nat]
    have sum_perm (xs ys : List Nat) (hp : xs.Perm ys) : xs.sum = ys.sum := by
      induction hp with
      | nil => rfl
      | cons a _ ih => simp [ih]
      | swap a b l => simp only [List.sum_cons]; omega
      | trans _ _ h1 h2 => exact h1.trans h2
    exact sum_perm _ _ (hperm.map (incidenceMaxTotalDegree s))
  apply degreeBounds_mono hp
  · rw [he]
    exact h.degreeBudget
  · exact Nat.le_refl _

/-- The complete marked reference satisfies the common support contract. -/
theorem markedReference_admissibleSupport {s : Scheme I H}
    {n cap : Nat} {f : GIR.CNF.Formula} (h : SchemeValid s n cap f)
    (eta : H) (axis : Nat) (x : Nat → Bool) :
    AdmissiblePolynomialSupport s.width cap (schemeMarkedReference s eta axis x) :=
  degreeBounds_admissibleSupport (markedReference_degreeBounds s n cap f h eta axis x) h.width_pos

/-- Every assignment's complete signed owner sum equals evaluation of
the one common marked reference. -/
theorem markedReference_recover (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (eta : H) (x : Nat → Bool) :
    ((List.range s.width).map fun axis =>
      ownedSum cap axis (schemeMarkedReference s eta axis x)).sum =
        atOne (schemeMarkedReference s eta 0 x) :=
  sum_ownedSum_eq_atOne_of_admissibleSupport (markedReference_admissibleSupport h eta 0 x)
    (polyEq_refl _) (fun a => schemeMarkedReference s eta a x)
    (fun a _ => markedReference_equiv_of_axis s eta a 0 x)

/-- The actual counter is the sum of evaluations of the common marked
reference with genuine advice. Only the Boolean evaluation bridge remains. -/
theorem countWithScheme_eq_sum_markedReferenceAtOne (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) :
    countWithScheme s cap = ((words s.variables.length).map fun w =>
      atOne (schemeMarkedReference s (s.advice (wordAssignment s w)) 0 (wordAssignment s w))).sum := by
  rw [countWithScheme_eq_sum_ownedMarkedCoefficients s n cap f h]
  congr 1
  apply List.map_congr_left
  intro w _
  exact markedReference_recover s n cap f h (s.advice (wordAssignment s w)) (wordAssignment s w)

#print axioms markedDecoder_equiv_common
#print axioms markedReference_equiv_of_axis
#print axioms markedReference_degreeBounds
#print axioms markedReference_admissibleSupport
#print axioms markedReference_recover
#print axioms countWithScheme_eq_sum_markedReferenceAtOne
end GIR.Counting
