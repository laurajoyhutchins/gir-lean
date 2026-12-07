import GIR.Complexity.EnumerationAccounting
import GIR.Geography.AdviceEnumeration
import GIR.Geography.OccupiedCodec
import Mathlib.Tactic

/-! The enumeration budget must hold for every legal advice vector,
including vectors not induced by any global assignment. -/
namespace GIR.Complexity
open GIR.Counting GIR.RobustRetrieval GIR.Embedding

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

private theorem domains_length_le (ds : List (List Int)) (K : Nat)
    (h : ∀ d ∈ ds, d.length ≤ K) :
    (ds.map List.length).prod ≤ K^ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm (K^ds.length) K]
    exact Nat.mul_le_mul hd ht

theorem hintDomains_card_bound (p : Prepared) (B : Nat)
    (h : ∀ b ∈ p.blocks, b.length ≤ B) :
    (hintDomains p |>.map List.length).prod ≤ (B+1)^(p.blocks.length*p.keys.length) := by
  have hh : ∀ dom ∈ hintDomains p, dom.length ≤ B+1 := by
    intro dom hd
    unfold hintDomains at hd
    obtain ⟨b,hb,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    simp
    exact h b hb
  simpa [hintDomains_width] using domains_length_le (hintDomains p) (B+1) hh

/-- A uniform fixed-width bound on the number of advice visits, using
the same packet size as the recovered historical codec. -/
theorem hintDomains_packet_bound (p : Prepared)
    (h : ∀ b ∈ p.blocks, b.length ≤ 2^(2*p.placement.k)) :
    (hintDomains p |>.map List.length).prod ≤
      2^(p.blocks.length*(p.keys.length*packetWidth p.placement.k)) := by
  have hb := hintDomains_card_bound p (2^(2*p.placement.k)) h
  have hp : 2^(2*p.placement.k)+1 ≤ 2^(packetWidth p.placement.k) := by
    unfold packetWidth
    rw [Nat.pow_succ]
    have hpos := Nat.two_pow_pos (2*p.placement.k)
    omega
  calc
    _ ≤ (2^(2*p.placement.k)+1)^(p.blocks.length*p.keys.length) := hb
    _ ≤ (2^(packetWidth p.placement.k))^(p.blocks.length*p.keys.length) :=
      Nat.pow_le_pow_left hp _
    _ = _ := by rw [← Nat.pow_mul]; congr 1; ac_rfl

theorem hintDomains_budget_bound (p : Prepared) (a b n : Nat)
    (hcap : ∀ block ∈ p.blocks, block.length ≤ 2^(2*p.placement.k))
    (hbudget : b*(p.blocks.length*(p.keys.length*packetWidth p.placement.k)) ≤ a*n)
    (hb : 0 < b) :
    (hintDomains p |>.map List.length).prod ≤ 2^(a*n/b) := by
  apply (hintDomains_packet_bound p hcap).trans
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbudget)

theorem place_hintDomains_capacity (g k n d : Nat) (f : Formula)
    (hg : 0 < g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    ∀ block ∈ (prepare (place g k n (f.map (List.map Prod.fst))) d f).blocks,
      block.length ≤ 2^(2*k) := by
  intro block hblock
  change block ∈ copies (place g k n (f.map (List.map Prod.fst))) at hblock
  have hc := place_copy_capacity g k n (f.map (List.map Prod.fst)) hg hv block hblock
  rw [databaseSizeRun_eq] at hc
  exact hc.trans (addresses_length_bound k)

/-- Exact physical term count bound from the nested block map in prepare,
not a bound on the number of nonzero semantic coefficients. -/
theorem prepare_terms_length_le (p : Placement) (d : Nat) (f : Formula)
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
  exact (List.length_filterMap_le _ _).trans (h block hblock)

#print axioms adviceVectors_entries
#print axioms hintDomains_entry_bound
#print axioms enumerated_advice_entry_bound
#print axioms enumerated_advice_row_bound
#print axioms hintDomains_card_bound
#print axioms hintDomains_packet_bound
#print axioms hintDomains_budget_bound
#print axioms place_hintDomains_capacity
#print axioms prepare_terms_length_le
end GIR.Complexity
