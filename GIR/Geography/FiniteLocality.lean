import GIR.Geography.SchemeCorrespondence
import GIR.Geography.PreparedView
import GIR.Scheme.Validity

open GIR.Scheme

open GIR.Algebra

/-! Concrete finite geometric correctness properties. -/
namespace GIR.Geography
open GIR.RobustRetrieval

theorem mismatches_coordinate (x y : Address) (axis : Nat)
    (hx : axis < x.length) (hy : axis < y.length) :
    (mismatches x y)[axis]! = (if x[axis]! == y[axis]! then 0 else 1) := by
  induction x generalizing y axis with
  | nil => simp at hx
  | cons a x ih =>
    cases y with
    | nil => simp at hy
    | cons b y =>
      cases axis with
      | zero => rfl
      | succ axis =>
        have h := ih y axis (by simpa using hx) (by simpa using hy)
        simpa only [mismatches,List.zipWith_cons_cons,List.getElem!_cons_succ] using h

structure FiniteLocality (p : Prepared) (n m : Nat) : Prop where
  lengths : p.placement.variables.length = n ∧ p.placement.predicates.length = m
  addresses : ∀ v ∈ p.placement.variables ++ p.placement.predicates,
    v.length = 2*p.placement.k ∧ ∀ c ∈ v, c < p.placement.g
  endpoints : ∀ i ∈ p.incidences, i.edge.1 < m ∧ i.edge.2 < n
  terms : ∀ i ∈ p.incidences, ∀ t ∈ i.terms, t.varId < n
  markers : ∀ i ∈ p.incidences, ∀ t ∈ i.terms, ∀ axis < 2*p.placement.k,
    t.degree[axis]! = (if p.placement.predicates[i.edge.1]![axis]! ==
      p.placement.variables[t.varId]![axis]! then 0 else 1)

theorem place_finite_locality (g k n d : Nat) (f : GIR.CNF.Formula) (hg : 0 < g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    FiniteLocality (prepare (place g k n (f.map (List.map Prod.fst))) d f) n f.length := by
  let rows := f.map (List.map Prod.fst)
  let q := place g k n rows
  let p := prepare q d f
  have he (i : Incidence) (hi : i ∈ p.incidences) : i.edge ∈ edges rows := by
    rw [← place_edges g k n rows]
    exact (prepared_edge_coverage q d f i.edge).mpr ⟨i,hi,rfl⟩
  have hs (s : Slot) (h : s ∈ q.slots) : s.edge ∈ edges rows := by
    rw [← place_edges g k n rows]
    exact List.mem_map.mpr ⟨s,h,rfl⟩
  change FiniteLocality p n f.length
  constructor
  · change ((List.range n).map (vertexColor g (2*k))).length = n ∧
      (predColors g (2*k) rows).length = f.length
    simp [predColors,rows]
  · exact colors_valid g (2*k) n rows hg
  · intro i hi
    have h := edge_indices n rows hv i.edge (he i hi)
    simpa [rows] using h
  · intro i hi t ht
    obtain ⟨c,hc,s,hsc,v,hvc,_,_,hvar,_,_,_⟩ := prepared_term_origin q d f i hi t ht
    have hslot := (copies_cover_slot q v).mpr ⟨c,hc,hvc⟩
    rw [hvar]
    exact (edge_indices n rows hv v.edge (hs v hslot)).2
  · intro i hi t ht axis ha
    obtain ⟨c,hc,s,hsc,v,hvc,hedge,_,hvar,_,_,hm⟩ :=
      prepared_term_origin q d f i hi t ht
    have hslot := (copies_cover_slot q v).mpr ⟨c,hc,hvc⟩
    have hslot' := (copies_cover_slot q s).mpr ⟨c,hc,hsc⟩
    have hv' := pair_valid g (2*k) n rows hg hv v.edge (hs v hslot)
    have hs' := pair_valid g (2*k) n rows hg hv s.edge (hs s hslot')
    change axis < 2*k at ha
    change t.degree[axis]! = (if q.predicates[i.edge.1]![axis]! ==
      q.variables[t.varId]![axis]! then 0 else 1)
    rw [hm,hedge,hvar]
    apply mismatches_coordinate
    · change axis < (pairOf q.variables q.predicates s.edge).2.length
      have hw : (pairOf q.variables q.predicates s.edge).2.length = 2*k := hs'.2.1
      rw [hw]
      exact ha
    · change axis < (pairOf q.variables q.predicates v.edge).1.length
      have hw : (pairOf q.variables q.predicates v.edge).1.length = 2*k := hv'.1.1
      rw [hw]
      exact ha

theorem direct_finite_locality (g k n : Nat) (f : GIR.CNF.Formula) (hg : 0 < g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    FiniteLocality (directPrepared g k n f) n f.length := by
  let p := directPrepared g k n f
  have he (i : Incidence) (hi : i ∈ p.incidences) : i.edge.1 < f.length ∧ i.edge.2 < n := by
    have hm : i.edge ∈ edges (f.map (List.map Prod.fst)) := by
      rw [← direct_edges g k n f]
      exact List.mem_map.mpr ⟨i,hi,rfl⟩
    simpa using edge_indices n (f.map (List.map Prod.fst)) hv i.edge hm
  change FiniteLocality p n f.length
  constructor
  · simp [p,directPrepared]
  · intro v hm
    change v ∈ List.replicate n (List.replicate (2*k) (0 : Nat)) ++
      List.replicate f.length (List.replicate (2*k) (0 : Nat)) at hm
    have h : v = List.replicate (2*k) 0 := by
      rcases List.mem_append.mp hm with h | h
      · exact (List.mem_replicate.mp h).2
      · exact (List.mem_replicate.mp h).2
    subst v
    change (List.replicate (2*k) (0 : Nat)).length = 2*k ∧
      ∀ c ∈ List.replicate (2*k) (0 : Nat), c < g
    refine ⟨by simp,?_⟩
    intro c hc
    rw [(List.mem_replicate.mp hc).2]
    exact hg
  · exact he
  · intro i hi t ht
    have hj := (he i hi).2
    obtain ⟨row,j,b,rfl⟩ := direct_incidence_origin g k n f i hi
    have ht' : t = ⟨j,1,List.replicate (2*k) 0⟩ := by simpa using ht
    subst t
    exact hj
  · intro i hi t ht axis ha
    have hj := he i hi
    obtain ⟨row,j,b,rfl⟩ := direct_incidence_origin g k n f i hi
    have ht' : t = ⟨j,1,List.replicate (2*k) 0⟩ := by simpa using ht
    subst t
    change axis < 2*k at ha
    change (List.replicate (2*k) (0 : Nat))[axis]! =
      (if ((List.replicate f.length (List.replicate (2*k) (0 : Nat)))[row]!)[axis]! ==
        ((List.replicate n (List.replicate (2*k) (0 : Nat)))[j]!)[axis]! then 0 else 1)
    rw [GIR.IndexedBlocks.get_replicate _ _ _ hj.1,
      GIR.IndexedBlocks.get_replicate _ _ _ hj.2,
      GIR.IndexedBlocks.get_replicate _ _ _ ha]
    rfl

theorem scheduled_finite_locality (a b g n : Nat) (f : GIR.CNF.Formula) (hg : 0 < g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    FiniteLocality (scheduledPrepared a b g n f) n f.length := by
  unfold scheduledPrepared
  dsimp only
  split
  · exact direct_finite_locality _ _ _ _ hg hv
  · exact place_finite_locality _ _ _ _ _ hg hv


set_option maxHeartbeats 2000000 in
/-- All already established dimensions, endpoint bounds, marker fidelity,
two-locality, exact Boolean retrieval and degree budget are exposed to
the generic interface. Incidence multiplicity and advice fibres are separate. -/
theorem scheduledScheme_dimensions_locality_and_exactness (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let p := scheduledPrepared a b g n f
    let s := preparedView p
    let cap := scheduledCap a b g n
    (0 < s.width) ∧ (0 < s.colors) ∧
    (s.variables.length = n ∧ s.predicates.length = f.length) ∧
    (∀ v ∈ s.variables ++ s.predicates,
      v.length = s.width ∧ ∀ c ∈ v, c < s.colors) ∧
    (∀ i ∈ s.incidences, (s.edge i).1 < f.length ∧ (s.edge i).2 < n) ∧
    (∀ i ∈ s.incidences, ∀ t ∈ s.terms i, t.varId < n) ∧
    (∀ i ∈ s.incidences, ∀ t ∈ s.terms i,
      t.degree.length = s.width ∧ ∀ axis < s.width,
      t.degree[axis]! = (if s.predicates[(s.edge i).1]![axis]! ==
        s.variables[t.varId]![axis]! then 0 else 1)) ∧
    (∀ i ∈ s.incidences, ∀ t ∈ s.terms i, ∀ axis < s.width,
      s.variables[t.varId]![axis]! = s.predicates[(s.edge i).1]![axis]! ∨
      s.variables[t.varId]![axis]! = s.variables[(s.edge i).2]![axis]!) ∧
    ((s.incidences.map fun i =>
      ((s.terms i).map fun t => t.degree.sum).foldl max 0).sum ≤ s.width * cap) ∧
    (∀ x : Nat → Bool, ∀ i ∈ s.incidences, ∀ axis < s.width,
      atOne (schemeLinearPart s (s.advice x) axis false i x) +
        atOne (schemeLinearPart s (s.advice x) axis true i x) =
        (if x (s.edge i).2 then 1 else 0)) := by
  dsimp only
  let p := scheduledPrepared a b g n f
  have hf := scheduled_finite_locality a b g n f (by omega) hv
  have hs := scheduled_scheme a b g n f ha hab hg hv
  have hk := scheduled_k_pos b (by omega)
  have hsupport := Bool.and_eq_true_iff.mp hs.support
  have hdim := hs.dimensions
  change p.placement.g = g ∧ p.placement.k = universalK (4*b) at hdim
  refine ⟨?_,?_,hf.lengths,hf.addresses,hf.endpoints,hf.terms,?_,?_,?_,?_⟩
  · change 0 < 2*p.placement.k
    omega
  · change 0 < p.placement.g
    omega
  · intro i hi t ht
    have hc := List.all_eq_true.mp hsupport.1 i hi
    have hc' := List.all_eq_true.mp hc t ht
    exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc').1, hf.markers i hi t ht⟩
  · intro i hi t ht axis haxis
    have hc := List.all_eq_true.mp hsupport.1 i hi
    have hc' := List.all_eq_true.mp hc t ht
    have hc'' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc').2 axis
      (List.mem_range.mpr haxis)
    rcases Bool.or_eq_true_iff.mp hc'' with hl | hr
    · exact Or.inl (beq_iff_eq.mp hl)
    · exact Or.inr (beq_iff_eq.mp hr)
  · change (p.incidences.map (fun i => (i.terms.map (fun t => t.degree.sum)).foldl max 0)).sum ≤
      (2*p.placement.k)*scheduledCap a b g n
    exact of_decide_eq_true hsupport.2
  · intro x i hi axis _
    exact hs.exactBoolean x axis i hi

#print axioms mismatches_coordinate
#print axioms place_finite_locality
#print axioms direct_finite_locality
#print axioms scheduled_finite_locality
#print axioms scheduledScheme_dimensions_locality_and_exactness

end GIR.Geography
