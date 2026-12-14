import GIR.Algebra.DegreeBounds
import GIR.Algebra.OwnershipPartition
import GIR.Counting.SchemeCounter
import GIR.Scheme.FunctionalContract
import GIR.Foundations.FiniteSums
import GIR.Foundations.ResourceFold

open GIR.Scheme

open GIR.Algebra

/-! Total-degree budget of the common decoder and coordinate lower bounds for selection truncation. -/
namespace GIR.Counting
open GIR.RobustRetrieval

/-! Incidence and split-decoder bounds. -/

/-- The same incidence budget appearing in the scheme's admission contract. -/
def incidenceMaxTotalDegree (s : Scheme I H) (i : I) : Nat :=
  ((s.terms i).map fun t => t.degree.sum).foldl max 0

private theorem foldl_max_mem (xs : List Nat) (a v : Nat) (hv : v ∈ xs) :
    v ≤ xs.foldl max a := by
  rw [List.foldl_max_eq_max (List.ne_nil_of_mem hv)]
  exact Nat.le_trans (List.le_max_of_mem hv) (Nat.le_max_right _ _)

theorem term_totalDegree_le_incidenceMaxTotalDegree (s : Scheme I H) (i : I) (t : LinearTerm)
    (ht : t ∈ s.terms i) : t.degree.sum ≤ incidenceMaxTotalDegree s i :=
  foldl_max_mem _ _ _ (List.mem_map.mpr ⟨t,ht,rfl⟩)

/-- Only the selected coordinate is needed for truncation. -/
def AxisLower (axis lo : Nat) (p : Poly) : Prop :=
  StoredExponentsSatisfy (fun e => axis < e.length ∧ lo ≤ e[axis]!) p

private theorem axisLower_scalar (w a : Nat) (ha : a < w) (z : Int) :
    AxisLower a 0 (scalar w z) := by
  apply storedExponentsSatisfy_scalar
  simp [ha]

private theorem axisLower_mul {a l r : Nat} (p q : Poly)
    (hp : AxisLower a l p) (hq : AxisLower a r q) : AxisLower a (l+r) (mul p q) := by
  exact storedExponentsSatisfy_mul (R := fun e => a < e.length ∧ l+r ≤ e[a]!) p q hp hq (by
    intro e f he hf
    refine ⟨by rw [List.length_zipWith]; omega,?_⟩
    rw [exponent_zipAdd_axis_eq e f a he.1 hf.1]
    omega)

private theorem axisLower_fold_map (a : Nat) (xs : List α) (f : α → Poly) (lo : α → Nat)
    (p : Poly) (b : Nat) (hp : AxisLower a b p)
    (h : ∀ t ∈ xs, AxisLower a (lo t) (f t)) :
    AxisLower a (b+(xs.map lo).sum) ((xs.map f).foldl mul p) := by
  have hf := GIR.ResourceAlgebra.natAdd.foldl_preserves xs
    (fun q t => mul q (f t)) lo (fun q d => AxisLower a d q) p b hp
    (fun t ht q d hq => axisLower_mul q (f t) hq (h t ht))
  change AxisLower a (b + GIR.ResourceAlgebra.natAdd.total lo xs)
    (xs.foldl (fun q t => mul q (f t)) p) at hf
  simpa only [GIR.ResourceAlgebra.total_natAdd, List.foldl_map] using hf

private theorem axisLower_product_map (w a : Nat) (ha : a < w) (xs : List α)
    (f : α → Poly) (lo : α → Nat) (h : ∀ t ∈ xs, AxisLower a (lo t) (f t)) :
    AxisLower a (xs.map lo).sum (product w (xs.map f)) := by
  simpa [product] using axisLower_fold_map a xs f lo (scalar w 1) 0 (axisLower_scalar w a ha 1) h

private theorem schemeLinearPart_axisLower (s : Scheme I H) (eta : H) (axis : Nat)
    (remote : Bool) (i : I) (x : Nat → Bool) (ha : axis < s.width)
    (hw : ∀ t ∈ s.terms i, t.degree.length = s.width) :
    AxisLower axis (if remote then 1 else 0) (schemeLinearPart s eta axis remote i x) := by
  unfold schemeLinearPart linearWith
  apply GIR.foldl_preserves (AxisLower axis (if remote then 1 else 0)) _ (s.terms i)
  · cases remote
    · exact axisLower_scalar s.width axis ha _
    · exact storedExponentsSatisfy_nil _
  · intro p t ht hp
    change AxisLower axis (if remote then 1 else 0) (if (t.degree[axis]! != 0) == remote && x t.varId then insertTerm t.degree t.coefficient p else p)
    by_cases h : ((t.degree[axis]! != 0) == remote && x t.varId) = true
    · rw [ite_eq_left h]
      refine storedExponentsSatisfy_insert _ _ _ ?_ hp
      refine ⟨by rw [hw t ht]; exact ha,?_⟩
      cases hr : remote
      · simp
      · have hn : t.degree[axis]! ≠ 0 := by simpa [hr] using (Bool.and_eq_true_iff.mp h).1
        simpa [hr] using Nat.one_le_iff_ne_zero.mpr hn
    · rw [ite_eq_right h]
      exact hp

private theorem schemeClausePart_axisLower (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) (ha : axis < s.width)
    (hw : ∀ z ∈ selected, ∀ t ∈ s.terms z.1, t.degree.length = s.width) :
    AxisLower axis 0 (schemeClausePart s eta axis row selected x) := by
  let ins := selected.filter (fun e => (s.edge e.1).1 == row)
  let f := clauseFactorWith sparseAlgebra s eta axis x
  have hf : ∀ z ∈ ins, AxisLower axis 0 (f z) := by
    intro z hz
    rcases z with ⟨i,b⟩
    have hm := (List.mem_filter.mp hz).1
    cases b
    · have hl := schemeLinearPart_axisLower s eta axis false i x ha (hw (i,false) hm)
      change AxisLower axis 0 (if s.positive i then add (scalar s.width 1) (neg (schemeLinearPart s eta axis false i x)) else schemeLinearPart s eta axis false i x)
      split
      · exact storedExponentsSatisfy_add _ _ (axisLower_scalar s.width axis ha 1) (storedExponentsSatisfy_neg _ hl)
      · exact hl
    · exact axisLower_scalar s.width axis ha _
  have hp := axisLower_product_map s.width axis ha ins f (fun _ => 0) hf
  rw [GIR.FiniteSums.sum_map_zero] at hp
  have hn := storedExponentsSatisfy_neg _ hp
  change AxisLower axis 0 (if ins.any Prod.snd then neg (product s.width (ins.map f)) else add (scalar s.width 1) (neg (product s.width (ins.map f))))
  split
  · exact hn
  · exact storedExponentsSatisfy_add _ _ (axisLower_scalar s.width axis ha 1) hn

def clusterSelectedRemoteIncidences (s : Scheme I H) (axis color : Nat) (selected : List (I × Bool)) :=
  selected.filter fun (i,b) => b && s.variables[(s.edge i).2]![axis]! == color

private theorem schemeClusterSum_axisLower (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) (ha : axis < s.width)
    (hw : ∀ z ∈ selected, ∀ t ∈ s.terms z.1, t.degree.length = s.width) :
    AxisLower axis (clusterSelectedRemoteIncidences s axis color selected).length
      (schemeClusterSum s eta gamma axis color selected) := by
  let vars := (List.range s.variables.length).filter fun j => s.variables[j]![axis]! == color
  let rows := (List.range s.predicates.length).filter fun i => s.predicates[i]![axis]! == color
  let remotes := clusterSelectedRemoteIncidences s axis color selected
  change AxisLower axis remotes.length ((words vars.length).foldl (clusterStepWith sparseAlgebra s eta gamma axis color selected vars rows remotes) [])
  apply GIR.foldl_preserves (AxisLower axis remotes.length) _ _ _ (storedExponentsSatisfy_nil _)
  intro p bits _ hp
  let assignment := fun j => (vars.zip bits).any (fun (v,b) => v == j && b)
  change AxisLower axis remotes.length (if s.localChecks eta gamma axis color assignment then
    add p (product s.width ((rows.map fun i => schemeClausePart s eta axis i selected assignment) ++
      (remotes.map fun z => schemeLinearPart s eta axis true z.1 assignment))) else p)
  split
  · apply storedExponentsSatisfy_add _ _ hp
    have h := axisLower_product_map s.width axis ha rows
      (fun i => schemeClausePart s eta axis i selected assignment) (fun _ => 0)
      (fun i _ => schemeClausePart_axisLower s eta axis i selected assignment ha hw)
    rw [GIR.FiniteSums.sum_map_zero] at h
    have h' := axisLower_fold_map axis remotes
      (fun z => schemeLinearPart s eta axis true z.1 assignment) (fun _ => 1) _ 0 h
      (fun z hz => schemeLinearPart_axisLower s eta axis true z.1 assignment ha (hw z (List.mem_filter.mp hz).1))
    change AxisLower axis remotes.length _
    simpa only [product,List.foldl_append,List.map_const',List.sum_replicate_nat,Nat.one_mul,Nat.mul_one,Nat.zero_add] using h'
  · exact hp

private theorem sum_partition (xs : List α) (ks : List Nat) (key : α → Nat)
    (f : α → Nat) (hn : ks.Nodup) (hm : ∀ x ∈ xs, key x ∈ ks) :
    (ks.map fun j => ((xs.filter fun x => key x == j).map f).sum).sum = (xs.map f).sum := by
  simpa using GIR.FiniteSums.sum_partition xs ks (fun x => some (key x)) f hn
    (fun x hx => ⟨key x, hm x hx, rfl⟩)

private theorem sum_one_map (xs : List α) : (xs.map fun _ => (1 : Nat)).sum = xs.length := by
  simp [List.map_const', List.sum_replicate_nat]

private theorem sum_cluster_remote_count (s : Scheme I H) (axis : Nat) (xs : List (I × Bool))
    (hv : ∀ z ∈ xs, s.variables[(s.edge z.1).2]![axis]! < s.colors) :
    ((List.range s.colors).map fun c => (clusterSelectedRemoteIncidences s axis c xs).length).sum =
      (xs.filter Prod.snd).length := by
  have he : (List.range s.colors).map (fun c => (clusterSelectedRemoteIncidences s axis c xs).length) =
      (List.range s.colors).map (fun c => (((xs.filter Prod.snd).filter fun z => s.variables[(s.edge z.1).2]![axis]! == c).map fun _ => 1).sum) := by
    apply List.map_congr_left
    intro c _
    rw [sum_one_map]
    congr 1
    simp only [clusterSelectedRemoteIncidences,List.filter_filter]
    congr 1
    funext z
    rcases z with ⟨i,b⟩
    simp [Bool.and_comm]
  rw [he,sum_partition (xs.filter Prod.snd) (List.range s.colors)
    (fun z => s.variables[(s.edge z.1).2]![axis]!) (fun _ => 1)
    List.nodup_range (fun z hz => List.mem_range.mpr (hv z (List.mem_filter.mp hz).1)),sum_one_map]

private theorem selected_mem_incidence (s : Scheme I H) (m : Mask)
    (hm : m.length = s.incidences.length) (z : I × Bool)
    (hz : z ∈ s.incidences.zip m) : z.1 ∈ s.incidences := by
  rw [← List.map_fst_zip (Nat.le_of_eq hm.symm)]
  exact List.mem_map.mpr ⟨z,hz,rfl⟩

private theorem weight_count (m : Mask) : m.countP id = weight m := by
  induction m with
  | nil => rfl
  | cons b m ih => cases b <;> simp [weight,ih,Nat.add_comm]

private theorem zip_selected_count (xs : List I) (m : Mask)
    (hm : m.length = xs.length) : ((xs.zip m).filter Prod.snd).length = weight m := by
  have h : (xs.zip m).map Prod.snd = m := List.map_snd_zip (Nat.le_of_eq hm)
  calc
    _ = (xs.zip m).countP Prod.snd := List.countP_eq_length_filter.symm
    _ = ((xs.zip m).map Prod.snd).countP id := by rw [List.countP_map]; rfl
    _ = weight m := by rw [h,weight_count]

theorem schemeContractProduct_axisLower_of_valid (s : Scheme I H) (h : SchemeValid s n cap f)
    (eta gamma : H) (axis : Nat) (m : Mask)
    (ha : axis < s.width) (hm : m.length = s.incidences.length) :
    AxisLower axis (weight m)
      (product s.width ((List.range s.colors).map fun c =>
        schemeClusterSum s eta gamma axis c (s.incidences.zip m))) := by
  let xs := s.incidences.zip m
  have hi : ∀ z ∈ xs, z.1 ∈ s.incidences := selected_mem_incidence s m hm
  have hw : ∀ z ∈ xs, ∀ t ∈ s.terms z.1, t.degree.length = s.width :=
    fun z hz t ht => (h.markers z.1 (hi z hz) t ht).1
  have hv : ∀ z ∈ xs, s.variables[(s.edge z.1).2]![axis]! < s.colors := by
    intro z hz
    have hb : (s.edge z.1).2 < s.variables.length := by
      rw [h.dimensions.1]
      exact (h.endpoints z.1 (hi z hz)).2
    apply h.addressCoordinateBound _ _ axis ha
    apply List.mem_append_left
    rw [getElem!_pos s.variables (s.edge z.1).2 hb]
    exact List.getElem_mem hb
  have hd := axisLower_product_map s.width axis ha (List.range s.colors)
    (fun color => schemeClusterSum s eta gamma axis color xs)
    (fun color => (clusterSelectedRemoteIncidences s axis color xs).length)
    (fun color _ => schemeClusterSum_axisLower s eta gamma axis color xs ha hw)
  rw [sum_cluster_remote_count s axis xs hv,zip_selected_count s.incidences m hm] at hd
  exact hd

/-- High-weight selections have no owned term, independently of total degree. -/
theorem schemeContract_eq_zero_of_weight_gt_cap (s : Scheme I H) (h : SchemeValid s n cap f)
    (eta gamma : H) (axis : Nat) (m : Mask)
    (ha : axis < s.width) (hm : m.length = s.incidences.length) (hc : cap < weight m) :
    schemeContract s eta gamma axis cap m = 0 := by
  have hd := schemeContractProduct_axisLower_of_valid s h eta gamma axis m ha hm
  simp only [schemeContract_unfold]
  have hn : (product s.width ((List.range s.colors).map fun c =>
      schemeClusterSum s eta gamma axis c (s.incidences.zip m))).filter
      (fun (e,_) => owner cap e == some axis) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    have hne : owner cap t.1 ≠ some axis := by
      intro ho
      have hu := (owner_eq_some_implies_firstEligible cap t.1 axis ho).2.1
      have hl := (hd t ht).2
      omega
    simp [hne]
  rw [hn]
  rfl

#print axioms term_totalDegree_le_incidenceMaxTotalDegree
#print axioms schemeContractProduct_axisLower_of_valid
#print axioms schemeContract_eq_zero_of_weight_gt_cap
end GIR.Counting
