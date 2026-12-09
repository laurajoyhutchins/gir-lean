import GIR.Complexity.Geography.RetrievalCoefficientBounds
import GIR.Geography.AdviceEnumeration
import GIR.Geography.SchemeCorrespondence
import GIR.Foundations.IndexedBlocks

/-! A core-only bound on actual enumerated advice and prepared term lists.
The proofs use the established placement, decoder, and advice definitions. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

theorem adviceVectors_entries (ds : List (List Int)) (eta : List Int)
    (he : eta ∈ adviceVectors ds) (B : Nat)
    (h : ∀ dom ∈ ds, ∀ v ∈ dom, v.natAbs ≤ B) :
    ∀ v ∈ eta, v.natAbs ≤ B := by
  induction ds generalizing eta with
  | nil =>
    have hz : eta = [] := by simpa [adviceVectors] using he
    subst eta
    simp
  | cons dom ds ih =>
    unfold adviceVectors at he
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he
    obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp he
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h dom (by simp) _ ha
    · exact ih tail ht (fun d hd => h d (List.mem_cons_of_mem _ hd)) v hv

theorem hintDomains_entry_bound (p : Prepared) (B : Nat)
    (h : ∀ b ∈ p.blocks, b.length ≤ B) :
    ∀ dom ∈ hintDomains p, ∀ z ∈ dom, z.natAbs ≤ B := by
  intro dom hd z hz
  unfold hintDomains at hd
  obtain ⟨b,hb,hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  have hj' := List.mem_range.mp hj
  simp
  exact Nat.le_trans (by omega : j ≤ b.length) (h b hb)

theorem enumerated_advice_entry_bound (p : Prepared) (eta : List Int)
    (he : eta ∈ adviceVectors (hintDomains p)) (B : Nat)
    (h : ∀ b ∈ p.blocks, b.length ≤ B) :
    ∀ z ∈ eta, z.natAbs ≤ B :=
  adviceVectors_entries _ _ he B (hintDomains_entry_bound p B h)

/-- The exact decoder's row lookup also satisfies the bound. Out-of-range
row indices give the empty list, so no unproved index premise is needed. -/
theorem enumerated_advice_row_bound (p : Prepared) (eta : List Int)
    (he : eta ∈ adviceVectors (hintDomains p)) (B j : Nat)
    (h : ∀ b ∈ p.blocks, b.length ≤ B) :
    ∀ z ∈ (unpack p.keys.length p.blocks.length eta)[j]!, z.natAbs ≤ B := by
  intro z hz
  let rows := unpack p.keys.length p.blocks.length eta
  have hf : rows.flatten = eta := by
    apply flatten_unpack_exact
    rw [adviceVectors_width _ _ he, hintDomains_width]
  have hz' : z ∈ rows.flatten := by
    change z ∈ rows[j]! at hz
    by_cases hj : j < rows.length
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hz
      exact List.mem_flatten.mpr ⟨rows[j], List.getElem_mem hj, hz⟩
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hz
      change z ∈ ([] : List Int) at hz
      simp at hz
  rw [hf] at hz'
  exact enumerated_advice_entry_bound p eta he B h z hz'

theorem place_hintDomains_capacity (g k n d : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    ∀ block ∈ (prepare (place g k n (f.map (List.map Prod.fst))) d f).blocks,
      block.length ≤ 2^(2*k) := by
  intro block hblock
  change block ∈ copies (place g k n (f.map (List.map Prod.fst))) at hblock
  have hc := place_copy_capacity g k n (f.map (List.map Prod.fst)) hg hv block hblock
  rw [databaseSizeRun_eq] at hc
  exact Nat.le_trans hc (addresses_length_bound k)

theorem prepare_terms_length_le (p : Placement) (d : Nat) (f : GIR.CNF.Formula)
    (i : Incidence) (hi : i ∈ (prepare p d f).incidences) (B : Nat)
    (h : ∀ block ∈ copies p, block.length ≤ B) :
    i.terms.length ≤ B := by
  change i ∈ (copies p).zipIdx.flatMap
    (fun z => z.1.map (preparedSlot p d f z.2 z.1)) at hi
  obtain ⟨block,hblock,j,hj,s,hs,he,ha⟩ :=
    GIR.IndexedBlocks.flatMap_origin (copies p) (preparedSlot p d f)
      (fun _ => (0 : Nat)) i hi
  rw [he]
  change (occupiedTerms p d block s).length ≤ B
  unfold occupiedTerms
  exact Nat.le_trans (List.length_filterMap_le _ _) (h block hblock)

theorem enumerated_prepare_linear_mass (p : Placement) (d : Nat) (f : GIR.CNF.Formula)
    (eta : List Int) (he : eta ∈ adviceVectors (hintDomains (prepare p d f)))
    (i : Incidence) (hi : i ∈ (prepare p d f).incidences)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) (B : Nat)
    (hb : ∀ block ∈ copies p, block.length ≤ B) :
    coefficientMass (schemeLinearPart (preparedView (prepare p d f))
      (unpack (prepare p d f).keys.length (prepare p d f).blocks.length eta)
      axis remote i x) ≤ 2^i.mask.length*(B+B) := by
  have hr := enumerated_advice_row_bound (prepare p d f) eta he B i.copy
    (by exact hb)
  have hm := prepare_linear_mass p d f _ i hi axis remote x B hr
  exact Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.add_le_add_left (prepare_terms_length_le p d f i hi B hb) B))

theorem enumerated_prepare_linear_mass_weight (p : Placement) (d : Nat) (f : GIR.CNF.Formula)
    (eta : List Int) (he : eta ∈ adviceVectors (hintDomains (prepare p d f)))
    (i : Incidence) (hi : i ∈ (prepare p d f).incidences)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) (B : Nat)
    (hb : ∀ block ∈ copies p, block.length ≤ B) :
    coefficientMass (schemeLinearPart (preparedView (prepare p d f))
      (unpack (prepare p d f).keys.length (prepare p d f).blocks.length eta)
      axis remote i x) ≤ 2^weight i.mask*B + B*2^(weight i.mask-1) := by
  have hr := enumerated_advice_row_bound (prepare p d f) eta he B i.copy
    (by exact hb)
  have hm := prepare_linear_mass_weight p d f _ i hi axis remote x B hr
  exact Nat.le_trans hm (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (prepare_terms_length_le p d f i hi B hb)) _)

theorem placed_enumerated_linear_mass (g k n d : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta : List Int)
    (he : eta ∈ adviceVectors (hintDomains (prepare (place g k n (f.map (List.map Prod.fst))) d f)))
    (i : Incidence)
    (hi : i ∈ (prepare (place g k n (f.map (List.map Prod.fst))) d f).incidences)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    coefficientMass (schemeLinearPart (preparedView p)
      (unpack p.keys.length p.blocks.length eta) axis remote i x) ≤ 2^(3*k+1) := by
  let pl := place g k n (f.map (List.map Prod.fst))
  let p := prepare pl d f
  have hb := place_hintDomains_capacity g k n d f hg hv
  have hm := enumerated_prepare_linear_mass_weight pl d f eta he i hi axis remote x (2^(2*k)) hb
  change i ∈ (copies pl).zipIdx.flatMap
    (fun z => z.1.map (preparedSlot pl d f z.2 z.1)) at hi
  obtain ⟨block,hblock,j,hj,slot,hs,hi',_⟩ :=
    GIR.IndexedBlocks.flatMap_origin (copies pl) (preparedSlot pl d f)
      (fun _ => (0 : Nat)) i hi
  have hslot : slot ∈ pl.slots := (copies_cover_slot pl slot).mpr ⟨block,hblock,hs⟩
  have hweight : weight i.mask = k := by
    rw [hi']
    change weight slot.mask = k
    exact ((mem_addresses k slot.mask).mp (place_mask_mem g k n _ slot hslot)).2
  rw [hweight] at hm
  exact Nat.le_trans hm (weighted_linear_budget k (2^(2*k)) (2^(2*k))
    (Nat.le_refl _) (Nat.le_refl _))

theorem direct_linear_mass (g k n : Nat) (f : GIR.CNF.Formula)
    (eta : Hints) (i : Incidence) (hi : i ∈ (directPrepared g k n f).incidences)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) :
    coefficientMass (schemeLinearPart (preparedView (directPrepared g k n f))
      eta axis remote i x) ≤ 1 := by
  obtain ⟨row,j,b,rfl⟩ := direct_incidence_origin g k n f i hi
  have h := schemeLinearPart_mass
    (preparedView (directPrepared g k n f)) eta axis remote
    ⟨(row,j),0,[],b,[⟨j,1,List.replicate (2*k) 0⟩]⟩ x
  cases remote <;>
    simpa [preparedView,directPrepared,GIR.Linear.constant,signedFold,lookup,weight] using h

theorem scheduled_enumerated_linear_mass (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared a b g n f)).domains)
    (i : Incidence) (hi : i ∈ (scheduledPrepared a b g n f).incidences)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) :
    let s := preparedView (scheduledPrepared a b g n f)
    coefficientMass (schemeLinearPart s (s.unpack eta) axis remote i x) ≤
      2^(3*universalK (4*b)+1) := by
  let k := universalK (4*b)
  by_cases hd : n < paddingThreshold g k
  · have hi' : i ∈ (directPrepared g k n f).incidences := by
      simpa [scheduledPrepared,k,hd] using hi
    have hh := direct_linear_mass g k n f
      ((preparedView (directPrepared g k n f)).unpack eta) i hi' axis remote x
    have hp : 1 ≤ 2^(3*k+1) := Nat.two_pow_pos _
    simpa [scheduledPrepared,k,hd] using Nat.le_trans hh hp
  · have hi' : i ∈ (prepare (place g k n (f.map (List.map Prod.fst))) (universalD a (4*b)) f).incidences := by
      simpa [scheduledPrepared,k,hd] using hi
    have he' : eta ∈ adviceVectors (hintDomains (prepare (place g k n (f.map (List.map Prod.fst))) (universalD a (4*b)) f)) := by
      simpa [scheduledPrepared,k,hd,preparedView] using he
    have hh := placed_enumerated_linear_mass g k n (universalD a (4*b)) f (by omega) hv eta he' i hi' axis remote x
    simpa [scheduledPrepared,k,hd,preparedView] using hh

#print axioms adviceVectors_entries
#print axioms hintDomains_entry_bound
#print axioms enumerated_advice_entry_bound
#print axioms enumerated_advice_row_bound
#print axioms place_hintDomains_capacity
#print axioms prepare_terms_length_le
#print axioms enumerated_prepare_linear_mass
#print axioms enumerated_prepare_linear_mass_weight
#print axioms placed_enumerated_linear_mass
#print axioms direct_linear_mass
#print axioms scheduled_enumerated_linear_mass
end GIR.Complexity
