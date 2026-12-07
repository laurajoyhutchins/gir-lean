import GIR.Counting.FactorDegree
import GIR.Counting.Algorithm

/-! Degree accounting through actual clause and cluster products. -/
namespace GIR.Counting
open GIR.RobustRetrieval

private theorem window_product_map (w a : Nat) (xs : List α)
    (f : α → Poly) (hi lo : α → Nat)
    (h : ∀ x ∈ xs, DegreeWindow w a (hi x) (lo x) (f x)) :
    DegreeWindow w a (xs.map hi).sum (xs.map lo).sum (product w (xs.map f)) := by
  let fs := xs.map fun x => (f x, hi x, lo x)
  have hf : ∀ t ∈ fs, DegreeWindow w a t.2.1 t.2.2 t.1 := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact h x hx
  simpa [fs,List.map_map,Function.comp_def] using degreeWindow_product w a fs hf

private theorem sum_zero_map (xs : List α) : (xs.map fun _ => (0 : Nat)).sum = 0 := by
  induction xs <;> simp_all

private theorem window_fold_add (w a hi lo : Nat) (xs : List α) (f : α → Poly)
    (ok : α → Bool) (acc : Poly) (ha : DegreeWindow w a hi lo acc)
    (hf : ∀ x ∈ xs, DegreeWindow w a hi lo (f x)) :
    DegreeWindow w a hi lo (xs.foldl (fun p x => if ok x then add p (f x) else p) acc) := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih _ _ (fun y hy => hf y (by simp [hy]))
    split
    · exact degreeWindow_add _ _ ha (hf x (by simp))
    · exact ha

def localBudget (s : Scheme I H) (z : I × Bool) : Nat :=
  if z.2 then 0 else incidenceDegreeBudget s z.1

def remoteBudget (s : Scheme I H) (z : I × Bool) : Nat :=
  if z.2 then incidenceDegreeBudget s z.1 else 0

def clauseEntries (s : Scheme I H) (row : Nat) (selected : List (I × Bool)) :=
  selected.filter (fun e => (s.edge e.1).1 == row)

def clauseBudget (s : Scheme I H) (row : Nat) (selected : List (I × Bool)) : Nat :=
  ((clauseEntries s row selected).map (localBudget s)).sum

/-- Selected incidences contribute only a scalar in their clause, so their
    degree budget is not charged twice when their remote factor is multiplied. -/
theorem schemeClausePart_degreeWindow (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool)
    (hw : ∀ z ∈ selected, ∀ t ∈ s.terms z.1, t.degree.length = s.width) :
    DegreeWindow s.width axis (clauseBudget s row selected) 0
      (schemeClausePart s eta axis row selected x) := by
  let ins := clauseEntries s row selected
  let f : I × Bool → Poly := fun (i,b) =>
    if b then scalar s.width (if s.positive i then -1 else 1) else
      let l := schemeLinearPart s eta axis false i x
      if s.positive i then add (scalar s.width 1) (neg l) else l
  have hf : ∀ z ∈ ins, DegreeWindow s.width axis (localBudget s z) 0 (f z) := by
    intro z hz
    rcases z with ⟨i,b⟩
    have hm := (List.mem_filter.mp hz).1
    cases b with
    | true => simpa [f,localBudget] using degreeWindow_scalar s.width axis (if s.positive i then -1 else 1)
    | false =>
      have hl := schemeLinearPart_degreeWindow s eta axis false i x (hw (i,false) hm)
      have hl' : DegreeWindow s.width axis (incidenceDegreeBudget s i) 0 (schemeLinearPart s eta axis false i x) := hl
      simp only [f,localBudget,Bool.false_eq_true,ite_false]
      split
      · exact degreeWindow_add _ _ (degreeWindow_mono (degreeWindow_scalar s.width axis 1) (Nat.zero_le _) (Nat.le_refl _)) (degreeWindow_neg _ hl')
      · exact hl'
  have hp := window_product_map s.width axis ins f (localBudget s) (fun _ => 0) hf
  rw [sum_zero_map] at hp
  have hn := degreeWindow_neg _ hp
  change DegreeWindow s.width axis (ins.map (localBudget s)).sum 0
    (if ins.any Prod.snd then neg (product s.width (ins.map f)) else
      add (scalar s.width 1) (neg (product s.width (ins.map f))))
  split
  · exact hn
  · exact degreeWindow_add _ _ (degreeWindow_mono (degreeWindow_scalar s.width axis 1) (Nat.zero_le _) (Nat.le_refl _)) hn

def clusterRows (s : Scheme I H) (axis color : Nat) : List Nat :=
  (List.range s.predicates.length).filter fun i => s.predicates[i]![axis]! == color

def clusterRemotes (s : Scheme I H) (axis color : Nat) (selected : List (I × Bool)) :=
  selected.filter fun (i,b) => b && s.variables[(s.edge i).2]![axis]! == color

def clusterBudget (s : Scheme I H) (axis color : Nat) (selected : List (I × Bool)) : Nat :=
  ((clusterRows s axis color).map fun row => clauseBudget s row selected).sum +
    ((clusterRemotes s axis color selected).map fun z => incidenceDegreeBudget s z.1).sum

private theorem sum_one_map (xs : List α) : (xs.map fun _ => (1 : Nat)).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

/-- Product window for heterogeneous clause and remote lists. -/
private theorem window_product_two (w a : Nat) (ps : List α) (qs : List β)
    (f : α → Poly) (g : β → Poly) (hi lo : α → Nat) (hj lj : β → Nat)
    (hp : ∀ x ∈ ps, DegreeWindow w a (hi x) (lo x) (f x))
    (hq : ∀ x ∈ qs, DegreeWindow w a (hj x) (lj x) (g x)) :
    DegreeWindow w a ((ps.map hi).sum + (qs.map hj).sum)
      ((ps.map lo).sum + (qs.map lj).sum) (product w (ps.map f ++ qs.map g)) := by
  let fs := (ps.map fun x => (f x,hi x,lo x)) ++ (qs.map fun x => (g x,hj x,lj x))
  have h : ∀ t ∈ fs, DegreeWindow w a t.2.1 t.2.2 t.1 := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact hp x hx
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact hq x hx
  simpa [fs,List.map_map,Function.comp_def] using degreeWindow_product w a fs h

/-- Local assignment summation does not change the degree window. -/
theorem schemeClusterSum_degreeWindow (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool))
    (hw : ∀ z ∈ selected, ∀ t ∈ s.terms z.1, t.degree.length = s.width) :
    DegreeWindow s.width axis (clusterBudget s axis color selected)
      (clusterRemotes s axis color selected).length
      (schemeClusterSum s eta gamma axis color selected) := by
  let vars := (List.range s.variables.length).filter fun j => s.variables[j]![axis]! == color
  let rows := clusterRows s axis color
  let remotes := clusterRemotes s axis color selected
  let assignment := fun bits j => (vars.zip bits).any (fun (v,b) => v == j && b)
  let f := fun bits => product s.width ((rows.map fun i => schemeClausePart s eta axis i selected (assignment bits)) ++
      (remotes.map fun z => schemeLinearPart s eta axis true z.1 (assignment bits)))
  let ok := fun bits => s.localChecks eta gamma axis color (assignment bits)
  change DegreeWindow s.width axis (clusterBudget s axis color selected) remotes.length
    ((words vars.length).foldl (fun p bits => if ok bits then add p (f bits) else p) [])
  apply window_fold_add _ _ _ _ _ _ _ _ (degreeWindow_nil _ _ _ _)
  intro bits _
  have hp : ∀ i ∈ rows, DegreeWindow s.width axis (clauseBudget s i selected) 0
      (schemeClausePart s eta axis i selected (assignment bits)) :=
    fun i _ => schemeClausePart_degreeWindow s eta axis i selected (assignment bits) hw
  have hq : ∀ z ∈ remotes, DegreeWindow s.width axis (incidenceDegreeBudget s z.1) 1
      (schemeLinearPart s eta axis true z.1 (assignment bits)) := by
    intro z hz
    exact schemeLinearPart_degreeWindow s eta axis true z.1 (assignment bits) (hw z (List.mem_filter.mp hz).1)
  have h := window_product_two s.width axis rows remotes _ _ (fun i => clauseBudget s i selected)
    (fun _ => 0) (fun z => incidenceDegreeBudget s z.1) (fun _ => 1) hp hq
  rw [sum_zero_map,sum_one_map,Nat.zero_add] at h
  exact h

private theorem sum_map_plus (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_filter_single (ks : List Nat) (k v : Nat)
    (hn : ks.Nodup) (hm : k ∈ ks) :
    (ks.map fun j => if k == j then v else 0).sum = v := by
  induction ks with
  | nil => simp at hm
  | cons j ks ih =>
    have hh := List.nodup_cons.mp hn
    by_cases he : k = j
    · subst j
      have hz : (ks.map fun j => if k == j then v else 0).sum = 0 := by
        have heq : (ks.map fun j => if k == j then v else 0) = ks.map (fun _ => 0) := by
          apply List.map_congr_left
          intro j hj
          have hne : k ≠ j := fun h => hh.1 (h ▸ hj)
          simp [hne]
        rw [heq,sum_zero_map]
      simp only [List.map_cons,List.sum_cons,beq_self_eq_true,ite_true,hz,Nat.add_zero]
    · have hm' : k ∈ ks := by simpa [he] using hm
      simp only [List.map_cons,List.sum_cons,beq_iff_eq,he,ite_false,Nat.zero_add]; simpa using ih hh.2 hm'

/-- Partition a weighted list by a duplicate-free key domain. Multiplicity of
    entries is retained even when two entries have identical keys or values. -/
private theorem sum_partition (xs : List α) (ks : List Nat) (key : α → Nat)
    (f : α → Nat) (hn : ks.Nodup) (hm : ∀ x ∈ xs, key x ∈ ks) :
    (ks.map fun j => ((xs.filter fun x => key x == j).map f).sum).sum = (xs.map f).sum := by
  induction xs with
  | nil => simpa using sum_zero_map ks
  | cons x xs ih =>
    have he : (ks.map fun j => (((x::xs).filter fun y => key y == j).map f).sum) =
        ks.map (fun j => (if key x == j then f x else 0) + ((xs.filter fun y => key y == j).map f).sum) := by
      apply List.map_congr_left
      intro j _
      by_cases h : key x = j <;> simp [h]
    rw [he,sum_map_plus,sum_filter_single ks (key x) (f x) hn (hm x (by simp)),ih (fun y hy => hm y (by simp [hy]))]
    rfl

private theorem sum_filter_remote (xs : List (I × Bool)) (s : Scheme I H) :
    ((xs.filter Prod.snd).map fun z => incidenceDegreeBudget s z.1).sum =
      (xs.map (remoteBudget s)).sum := by
  induction xs with
  | nil => rfl
  | cons z xs ih => rcases z with ⟨i,b⟩; cases b <;> simp [remoteBudget,ih]

private theorem sum_budget_split (xs : List (I × Bool)) (s : Scheme I H) :
    (xs.map (localBudget s)).sum + (xs.map (remoteBudget s)).sum =
      (xs.map fun z => incidenceDegreeBudget s z.1).sum := by
  rw [← sum_map_plus]
  congr 1
  apply List.map_congr_left
  intro z _
  rcases z with ⟨i,b⟩
  cases b <;> simp [localBudget,remoteBudget]

private theorem sum_cluster_budget (s : Scheme I H) (axis : Nat) (xs : List (I × Bool))
    (hr : ∀ z ∈ xs, (s.edge z.1).1 < s.predicates.length)
    (hc : ∀ row < s.predicates.length, s.predicates[row]![axis]! < s.colors)
    (hv : ∀ z ∈ xs, s.variables[(s.edge z.1).2]![axis]! < s.colors) :
    ((List.range s.colors).map fun c => clusterBudget s axis c xs).sum =
      (xs.map fun z => incidenceDegreeBudget s z.1).sum := by
  unfold clusterBudget clusterRows
  rw [sum_map_plus]
  rw [sum_partition (List.range s.predicates.length) (List.range s.colors)
    (fun row => s.predicates[row]![axis]!) (fun row => clauseBudget s row xs)
    List.nodup_range (fun row h => List.mem_range.mpr (hc row (List.mem_range.mp h)))]
  unfold clauseBudget clauseEntries
  rw [sum_partition xs (List.range s.predicates.length) (fun z => (s.edge z.1).1)
    (localBudget s) List.nodup_range (fun z hz => List.mem_range.mpr (hr z hz))]
  have he : (List.range s.colors).map (fun c => ((clusterRemotes s axis c xs).map fun z => incidenceDegreeBudget s z.1).sum) =
      (List.range s.colors).map (fun c => (((xs.filter Prod.snd).filter fun z => s.variables[(s.edge z.1).2]![axis]! == c).map fun z => incidenceDegreeBudget s z.1).sum) := by
    apply List.map_congr_left
    intro c _
    simp only [clusterRemotes,List.filter_filter]
    congr 3
    funext z
    rcases z with ⟨i,b⟩
    simp [Bool.and_comm]
  rw [he,sum_partition (xs.filter Prod.snd) (List.range s.colors)
    (fun z => s.variables[(s.edge z.1).2]![axis]!) (fun z => incidenceDegreeBudget s z.1)
    List.nodup_range (fun z hz => List.mem_range.mpr (hv z (List.mem_filter.mp hz).1)),sum_filter_remote,sum_budget_split]

private theorem sum_cluster_remote_count (s : Scheme I H) (axis : Nat) (xs : List (I × Bool))
    (hv : ∀ z ∈ xs, s.variables[(s.edge z.1).2]![axis]! < s.colors) :
    ((List.range s.colors).map fun c => (clusterRemotes s axis c xs).length).sum =
      (xs.filter Prod.snd).length := by
  have he : (List.range s.colors).map (fun c => (clusterRemotes s axis c xs).length) =
      (List.range s.colors).map (fun c => (((xs.filter Prod.snd).filter fun z => s.variables[(s.edge z.1).2]![axis]! == c).map fun _ => 1).sum) := by
    apply List.map_congr_left
    intro c _
    rw [sum_one_map]
    congr 1
    simp only [clusterRemotes,List.filter_filter]
    congr 1
    funext z
    rcases z with ⟨i,b⟩
    simp [Bool.and_comm]
  rw [he,sum_partition (xs.filter Prod.snd) (List.range s.colors)
    (fun z => s.variables[(s.edge z.1).2]![axis]!) (fun _ => 1)
    List.nodup_range (fun z hz => List.mem_range.mpr (hv z (List.mem_filter.mp hz).1)),sum_one_map]

/-- The actual product over all clusters charges each incidence budget once
and each selected remote occurrence once, without distinctness assumptions. -/
theorem schemeContractProduct_degreeWindow (s : Scheme I H) (eta gamma : H) (axis : Nat)
    (selected : List (I × Bool))
    (hw : ∀ z ∈ selected, ∀ t ∈ s.terms z.1, t.degree.length = s.width)
    (hr : ∀ z ∈ selected, (s.edge z.1).1 < s.predicates.length)
    (hc : ∀ row < s.predicates.length, s.predicates[row]![axis]! < s.colors)
    (hv : ∀ z ∈ selected, s.variables[(s.edge z.1).2]![axis]! < s.colors) :
    DegreeWindow s.width axis (selected.map fun z => incidenceDegreeBudget s z.1).sum
      (selected.filter Prod.snd).length
      (product s.width ((List.range s.colors).map fun color => schemeClusterSum s eta gamma axis color selected)) := by
  have h := window_product_map s.width axis (List.range s.colors)
    (fun color => schemeClusterSum s eta gamma axis color selected)
    (fun color => clusterBudget s axis color selected)
    (fun color => (clusterRemotes s axis color selected).length)
    (fun color _ => schemeClusterSum_degreeWindow s eta gamma axis color selected hw)
  rw [sum_cluster_budget s axis selected hr hc hv,sum_cluster_remote_count s axis selected hv] at h
  exact h

#print axioms schemeClausePart_degreeWindow
#print axioms schemeClusterSum_degreeWindow
#print axioms schemeContractProduct_degreeWindow
end GIR.Counting
