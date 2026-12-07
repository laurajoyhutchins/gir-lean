import GIR.Counting.CountingObservation
import GIR.Algebra.OwnershipRecovery
import GIR.Counting.FactorDegree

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
    by_cases hd : t.degree[axis]! = 0
    · have hb : (t.degree[axis]! != 0) = false := by simp [hd]
      cases hx : x t.varId <;>
        simp [hb,hx,observe_insert] <;> omega
    · have hb : (t.degree[axis]! != 0) = true := by simpa using hd
      cases hx : x t.varId <;>
        simp [hb,hx,observe_insert] <;> omega

theorem markedDecoder_full (s : Scheme I H) (eta : H) (axis : Nat) (i : I) (x : Nat → Bool) :
    PolyEq (markedDecoder s eta axis i x)
      (fullFold (s.terms i) x (scalar s.width (s.adviceConstant eta i))) := by
  intro w
  unfold markedDecoder
  rw [observe_add]
  exact observe_split_fold w (s.terms i) x axis
    (scalar s.width (s.adviceConstant eta i)) (scalar s.width 0)
    (scalar s.width (s.adviceConstant eta i)) (by simp [observe_scalar])

theorem markedDecoder_axis_independent (s : Scheme I H) (eta : H)
    (a b : Nat) (i : I) (x : Nat → Bool) :
    PolyEq (markedDecoder s eta a i x) (markedDecoder s eta b i x) :=
  polyEq_trans (markedDecoder_full s eta a i x) (polyEq_symm (markedDecoder_full s eta b i x))

private theorem markedUnsatisfied_axis_independent (s : Scheme I H) (eta : H)
    (a b : Nat) (i : I) (x : Nat → Bool) :
    PolyEq (markedUnsatisfied s eta a i x) (markedUnsatisfied s eta b i x) := by
  intro w
  have he := markedDecoder_axis_independent s eta a b i x w
  cases hp : s.positive i <;> simp [markedUnsatisfied,hp,observe_add,observe_neg,he]

/-- Coordinate splits preserve every coefficient, not just evaluation at one. -/
theorem markedReference_axis_independent (s : Scheme I H) (eta : H)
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
    (hi : α → Nat) (h : ∀ t ∈ xs, DegreeWindow w a (hi t) 0 (p t)) :
    DegreeWindow w a (xs.map hi).sum 0 (product w (xs.map p)) := by
  let fs := xs.map fun t => (p t,hi t,(0 : Nat))
  have hf : ∀ t ∈ fs, DegreeWindow w a t.2.1 t.2.2 t.1 := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact h v hv
  have hz : (xs.map (fun _ => (0 : Nat))).sum = 0 := by induction xs <;> simp_all
  simpa [fs,List.map_map,Function.comp_def,hz] using degreeWindow_product w a fs hf

private theorem markedUnsatisfied_degree (s : Scheme I H) (eta : H) (a : Nat)
    (i : I) (x : Nat → Bool)
    (hw : ∀ t ∈ s.terms i, t.degree.length = s.width) :
    DegreeWindow s.width a (incidenceDegreeBudget s i) 0 (markedUnsatisfied s eta a i x) := by
  have hl := schemeLinearPart_degreeWindow s eta a false i x hw
  have hr := degreeWindow_mono (schemeLinearPart_degreeWindow s eta a true i x hw)
    (Nat.le_refl _) (Nat.zero_le _)
  have hd : DegreeWindow s.width a (incidenceDegreeBudget s i) 0 (markedDecoder s eta a i x) :=
    degreeWindow_add _ _ hl hr
  unfold markedUnsatisfied
  split
  · exact degreeWindow_add _ _
      (degreeWindow_mono (degreeWindow_scalar s.width a 1) (Nat.zero_le _) (Nat.le_refl _))
      (degreeWindow_neg _ hd)
  · exact hd

private theorem sum_flatMap_nat (xs : List α) (ys : α → List β) (v : β → Nat) :
    ((xs.flatMap ys).map v).sum = (xs.map fun x => ((ys x).map v).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

theorem markedReference_degreeWindow (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (a : Nat) (x : Nat → Bool) :
    DegreeWindow s.width a (s.width*cap) 0 (schemeMarkedReference s eta a x) := by
  let cost := fun row => ((rowIncidences s row).map (incidenceDegreeBudget s)).sum
  have hrow (row : Nat) :
      DegreeWindow s.width a (cost row) 0 (schemeMarkedClause s eta a row x) := by
    have hp := product_degree_map s.width a (rowIncidences s row)
      (fun i => markedUnsatisfied s eta a i x) (incidenceDegreeBudget s)
      (fun i hi => markedUnsatisfied_degree s eta a i x
        (fun t ht => (h.markers i (List.mem_filter.mp hi).1 t ht).1))
    unfold schemeMarkedClause
    exact degreeWindow_add _ _
      (degreeWindow_mono (degreeWindow_scalar s.width a 1) (Nat.zero_le _) (Nat.le_refl _))
      (degreeWindow_neg _ hp)
  have hp := product_degree_map s.width a (List.range s.predicates.length)
    (fun row => schemeMarkedClause s eta a row x) cost (fun row _ => hrow row)
  have hperm := bucket_perm (fun i => (s.edge i).1) (List.range s.predicates.length)
    s.incidences List.nodup_range (fun i hi => List.mem_range.mpr (by
      rw [h.dimensions.2]
      exact (h.endpoints i hi).1))
  have he : ((List.range s.predicates.length).map cost).sum =
      (s.incidences.map (incidenceDegreeBudget s)).sum := by
    unfold cost rowIncidences
    rw [← sum_flatMap_nat]
    have sum_perm (xs ys : List Nat) (hp : xs.Perm ys) : xs.sum = ys.sum := by
      induction hp with
      | nil => rfl
      | cons a _ ih => simp [ih]
      | swap a b l => simp only [List.sum_cons]; omega
      | trans _ _ h1 h2 => exact h1.trans h2
    exact sum_perm _ _ (hperm.map (incidenceDegreeBudget s))
  apply degreeWindow_mono hp
  · rw [he]
    exact h.degreeBudget
  · exact Nat.le_refl _

/-- Every assignment's complete signed owner sum equals evaluation of
the one common marked reference. -/
theorem markedReference_recover (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (x : Nat → Bool) :
    ((List.range s.width).map fun axis =>
      ownedSum cap axis (schemeMarkedReference s eta axis x)).sum =
        atOne (schemeMarkedReference s eta 0 x) :=
  common_reference_owner_recovery (markedReference_degreeWindow s n cap f h eta 0 x)
    h.width_pos (polyEq_refl _) (fun a => schemeMarkedReference s eta a x)
    (fun a _ => markedReference_axis_independent s eta a 0 x)

/-- The actual counter is the sum of evaluations of the common marked
reference with genuine advice. Only the Boolean evaluation bridge remains. -/
theorem countScheme_common_reference (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) :
    countScheme s cap = ((words s.variables.length).map fun w =>
      atOne (schemeMarkedReference s (s.advice (wordAssignment s w)) 0 (wordAssignment s w))).sum := by
  rw [countScheme_marked_observation s n cap f h]
  congr 1
  apply List.map_congr_left
  intro w _
  exact markedReference_recover s n cap f h (s.advice (wordAssignment s w)) (wordAssignment s w)

#print axioms markedDecoder_full
#print axioms markedReference_axis_independent
#print axioms markedReference_degreeWindow
#print axioms markedReference_recover
#print axioms countScheme_common_reference
end GIR.Counting
