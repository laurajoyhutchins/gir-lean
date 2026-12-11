import GIR.Complexity.Polynomial.ClusterStructuralCost
import GIR.Complexity.Polynomial.PolynomialSupportBounds
import GIR.Foundations.ResourceFold
import GIR.Counting.DegreeAccounting
import GIR.Geography.Certification
import Lean.Elab.Tactic.Omega

/-! Discharge the cluster-receipt factor premises using the existing
native total-degree certificate. No separate marker axiom, cost oracle,
or bound on nonrepresented incidences is introduced. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

private theorem sum_mem_le (xs : List Nat) (v : Nat) (hv : v ∈ xs) :
    v ≤ xs.sum := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · simp
    · have h := ih hv
      simp only [List.sum_cons]
      omega

private theorem zip_charge_le (xs : List α) (ys : List Bool) (cost : α → Nat) :
    ((xs.zip ys).map fun z => cost z.1).sum ≤ (xs.map cost).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys => simpa [List.zip_cons_cons] using Nat.add_le_add_left (ih ys) (cost a)

private theorem zip_left_mem (xs : List α) (ys : List Bool) (z : α × Bool)
    (hz : z ∈ xs.zip ys) : z.1 ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at hz
  | cons a xs ih =>
    cases ys with
    | nil => simp at hz
    | cons b ys =>
      simp only [List.zip_cons_cons,List.mem_cons] at hz
      rcases hz with he | he
      · subst z; simp
      · exact List.mem_cons_of_mem _ (ih ys he)

private theorem filter_charge_le (xs : List α) (ok : α → Bool) (cost : α → Nat)
    :
    ((xs.filter ok).map cost).sum ≤ (xs.map cost).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases ha : ok a <;> simp [List.filter_cons,ha] <;> omega

theorem degreeBounds_keysWithin {u axis D lo : Nat} {p : Poly}
    (h : DegreeBounds u axis D lo p) : KeysWithin (BoundedKey u D) p := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  have hh := h t ht
  exact ⟨hh.1,fun j hj => (sum_mem_le t.1 j hj).trans hh.2.1⟩

theorem schemeClausePart_keys_nodup (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) :
    (keys (schemeClausePart s eta axis row selected x)).Nodup := by
  simp only [schemeClausePart_unfold]
  split
  · simpa [keys,neg,List.map_map,Function.comp_def] using
      product_keys_nodup s.width
        ((selected.filter fun e => (s.edge e.1).1 == row).map fun (i,b) =>
          if b then scalar s.width (if s.positive i then -1 else 1) else
            let l := schemeLinearPart s eta axis false i x
            if s.positive i then add (scalar s.width 1) (neg l) else l)
  · exact keys_add_nodup _ _ (scalar_keys_nodup s.width 1)

theorem clusterFactors_length_le (s : Scheme I H) (eta : H) (axis color : Nat)
    (selection : Mask) (x : Nat → Bool) :
    (clusterFactors s eta axis color (s.incidences.zip selection) x).length ≤
      s.predicates.length+s.incidences.length := by
  unfold clusterFactors
  dsimp only
  simp only [List.length_append,List.length_map]
  have hr := List.length_filter_le
    (fun i => (s.predicates[i]!)[axis]! == color) (List.range s.predicates.length)
  rw [List.length_range] at hr
  have hm := List.length_filter_le
    (fun (i,b) => b && (s.variables[(s.edge i).2]!)[axis]! == color)
    (s.incidences.zip selection)
  have hl : (s.incidences.zip selection).length ≤ s.incidences.length := by simp
  exact Nat.add_le_add hr (hm.trans hl)

private theorem clauseDegreeBound_le_selected (s : Scheme I H) (row : Nat)
    (selected : List (I × Bool)) :
    clauseDegreeBound s row selected ≤
      (selected.map fun z => incidenceMaxTotalDegree s z.1).sum := by
  unfold clauseDegreeBound clauseIncidenceChoices
  have h (zs : List (I × Bool)) :
      (zs.map (unselectedIncidenceDegree s)).sum ≤
        (zs.map fun z => incidenceMaxTotalDegree s z.1).sum := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      rcases z with ⟨i,b⟩
      cases b <;> simp [unselectedIncidenceDegree] <;> omega
  exact (h _).trans (filter_charge_le selected _ _)

/-- Every factor in the actual list has unique stored keys and coordinate
degrees bounded by the existing global total-degree budget. Applies to
all masks, even truncated or malformed masks, since zip only drops slots. -/
theorem clusterFactors_support_of_valid (s : Scheme I H)
    (h : SchemeValid s n cap f) (eta : H) (axis color : Nat)
    (selection : Mask) (x : Nat → Bool) (p : Poly)
    (hp : p ∈ clusterFactors s eta axis color (s.incidences.zip selection) x) :
    KeysWithin (BoundedKey s.width (s.width*cap)) p ∧ (keys p).Nodup := by
  let selected := s.incidences.zip selection
  have hb : (selected.map fun z => incidenceMaxTotalDegree s z.1).sum ≤ s.width*cap :=
    (zip_charge_le s.incidences selection (incidenceMaxTotalDegree s)).trans h.degreeBudget
  have hw : ∀ z ∈ selected, ∀ t ∈ s.terms z.1, t.degree.length = s.width :=
    fun z hz t ht => (h.markers z.1 (zip_left_mem _ _ z hz) t ht).1
  unfold clusterFactors at hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨row,_,rfl⟩ := List.mem_map.mp hp
    have hd := schemeClausePart_degreeBounds s eta axis row selected x hw
    exact ⟨degreeBounds_keysWithin (degreeBounds_mono hd
      ((clauseDegreeBound_le_selected s row selected).trans hb) (le_refl 0)),
      schemeClausePart_keys_nodup s eta axis row selected x⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    rcases z with ⟨i,b⟩
    have hsel : (i,b) ∈ selected := (List.mem_filter.mp hz).1
    have hi := sum_mem_le (selected.map fun z => incidenceMaxTotalDegree s z.1)
      (incidenceMaxTotalDegree s i) (List.mem_map.mpr ⟨(i,b),hsel,rfl⟩)
    have hd := schemeLinearPart_degreeBounds s eta axis true i x (hw (i,b) hsel)
    exact ⟨degreeBounds_keysWithin (degreeBounds_mono hd (hi.trans hb) (le_refl _)),
      schemeLinearPart_keys_nodup s eta axis true i x⟩

theorem clusterPolynomialReceipt_cost_of_valid (s : Scheme I H)
    (h : SchemeValid s n cap f) (eta gamma : H) (axis color : Nat)
    (selection : Mask) :
    let F := s.predicates.length+s.incidences.length
    let D := s.width*cap
    let K := (F*D+1)^s.width
    let B := clusterVariableCount s axis color
    (clusterPolynomialReceipt s eta gamma axis color (s.incidences.zip selection)).2 ≤
      (2*B+1)*2^(B+1) +
        (((((K+2)*K+1)*K+1)*F)+((K+2)*K)+2)*2^B :=
  clusterPolynomialReceipt_cost s eta gamma axis color (s.incidences.zip selection)
    (s.width*cap) (s.predicates.length+s.incidences.length)
    (clusterFactors_length_le s eta axis color selection)
    (fun x p hp => clusterFactors_support_of_valid s h eta axis color selection x p hp)

#print axioms degreeBounds_keysWithin
#print axioms schemeClausePart_keys_nodup
#print axioms clusterFactors_length_le
#print axioms clusterFactors_support_of_valid
#print axioms clusterPolynomialReceipt_cost_of_valid

namespace PreparedBatchProduction

/-- Reuse the certified support and count of actual assignment factors
at every cluster accumulation prefix. No inference from final cancellation. -/
theorem clusterSum_support (s : Scheme I H) (hs : SchemeValid s n cap f)
    (eta gamma : H) (axis color : Nat) (mask : Mask) :
    let F := s.predicates.length+s.incidences.length
    let D := s.width*cap
    KeysWithin (BoundedKey s.width (F*D))
      (schemeClusterSum s eta gamma axis color (s.incidences.zip mask)) ∧
    (keys (schemeClusterSum s eta gamma axis color (s.incidences.zip mask))).Nodup := by
  dsimp only
  let F := s.predicates.length+s.incidences.length
  let D := s.width*cap
  let sel := s.incidences.zip mask
  let Q := fun q : Poly => KeysWithin (BoundedKey s.width (F*D)) q ∧ (keys q).Nodup
  let step := fun acc bits =>
    if s.localChecks eta gamma axis color (clusterAssignment s axis color bits) then
      add acc (product s.width
        (clusterFactors s eta axis color sel (clusterAssignment s axis color bits)))
    else acc
  have hbase : Q [] := by simp [Q,KeysWithin,keys]
  have hstep : ∀ bits ∈ words (clusterVariableCount s axis color), ∀ acc,
      Q acc → Q (step acc bits) := by
    intro bits _ acc ha
    let x := clusterAssignment s axis color bits
    let fs := clusterFactors s eta axis color sel x
    have hf := clusterFactors_length_le s eta axis color mask x
    have hfs := clusterFactors_support_of_valid s hs eta axis color mask x
    have hp : KeysWithin (BoundedKey s.width (F*D)) (product s.width fs) := by
      intro e he
      have hb := product_support s.width D fs (fun q hq => (hfs q hq).1) e he
      exact ⟨hb.1,fun j hj => (hb.2 j hj).trans (Nat.mul_le_mul_right D hf)⟩
    change Q (if s.localChecks eta gamma axis color x then add acc (product s.width fs) else acc)
    split
    · exact ⟨keysWithin_add _ _ _ ha.1 hp,keys_add_nodup _ _ ha.2⟩
    · exact ha
  have h := GIR.foldl_preserves Q step (words (clusterVariableCount s axis color)) [] hbase
    (fun acc bits hb ha => hstep bits hb acc ha)
  rw [← clusterPolynomialReceipt_value]
  simp only [clusterPolynomialReceipt,wordsReceipt_value]
  rw [foldReceipt_value _ _ (clusterStepReceipt_value s eta gamma axis color sel)]
  exact h

#print axioms clusterSum_support
end PreparedBatchProduction

end GIR.Complexity
