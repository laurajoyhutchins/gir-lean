import GIR.Geography.FiniteLocality
import GIR.Geography.PreparedSupport

open GIR.Scheme

/-! The actual side-specific consistency checks depend only on variables
in the cluster performing the check. -/
namespace GIR.Geography
open GIR.RobustRetrieval

private theorem all_congr_mem (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.all_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem hintVector_side_congr (keys : List Mask) (b : List Slot)
    (x y : Nat → Bool) (side : Slot → Bool)
    (h : ∀ t ∈ b, side t = true → x t.edge.2 = y t.edge.2) :
    hintVector keys b x side = hintVector keys b y side := by
  unfold hintVector
  apply List.map_congr_left
  intro u _
  have hf : b.filter (fun t => side t && disjoint u t.mask && x t.edge.2) =
      b.filter (fun t => side t && disjoint u t.mask && y t.edge.2) := by
    apply List.filter_congr
    intro t ht
    by_cases hs : side t = true
    · rw [h t ht hs]
    · have hn : side t = false := Bool.eq_false_iff.mpr hs
      simp [hn]
  rw [hf]

theorem place_checks_congr (g k n d : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hk : 0 < k)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta gamma : Hints) (axis color : Nat) (ha : axis < 2*k)
    (x y : Nat → Bool)
    (h : clusterAgree (preparedView (prepare (place g k n (f.map (List.map Prod.fst))) d f))
      axis color x y) :
    localChecks (prepare (place g k n (f.map (List.map Prod.fst))) d f) eta gamma axis color x =
      localChecks (prepare (place g k n (f.map (List.map Prod.fst))) d f) eta gamma axis color y := by
  let rows := f.map (List.map Prod.fst)
  let q := place g k n rows
  let p := prepare q d f
  change localChecks p eta gamma axis color x = localChecks p eta gamma axis color y
  unfold localChecks
  apply all_congr_mem
  intro z hz
  have hb := (GIR.IndexedBlocks.map_get_of_mem_zipIdx p.blocks (fun _ => (0 : Nat)) z hz).1
  rcases z with ⟨b,i⟩
  cases b with
  | nil => rfl
  | cons s rest =>
    change s :: rest ∈ copies q at hb
    have hmem : s ∈ s :: rest := by simp
    have hslot (t : Slot) (ht : t ∈ s :: rest) : t.edge.2 < n := by
      have hq := (copies_cover_slot q t).mpr ⟨s :: rest,hb,ht⟩
      have he : t.edge ∈ edges rows := by
        rw [← place_edges g k n rows]
        exact List.mem_map.mpr ⟨t,hq,rfl⟩
      exact (edge_indices n rows hv t.edge he).2
    have hl (hc : color = s.labels.1[axis]!) :
        hintVector p.keys (s :: rest) x (fun t => !t.mask[axis]!) =
          hintVector p.keys (s :: rest) y (fun t => !t.mask[axis]!) := by
      apply hintVector_side_congr
      intro t ht hside
      have hs := occupied_slot_side g k n rows hg hk hv _ hb s t hmem ht axis ha
      have hm : t.mask[axis]! = false := by simpa using hside
      apply h t.edge.2
      · simpa [preparedView,prepare,place] using hslot t ht
      · change q.variables[t.edge.2]![axis]! = color
        simpa [hm,hc] using hs
    have hr (hc : color = s.labels.2[axis]!) :
        hintVector p.keys (s :: rest) x (fun t => t.mask[axis]!) =
          hintVector p.keys (s :: rest) y (fun t => t.mask[axis]!) := by
      apply hintVector_side_congr
      intro t ht hm
      have hs := occupied_slot_side g k n rows hg hk hv _ hb s t hmem ht axis ha
      apply h t.edge.2
      · simpa [preparedView,prepare,place] using hslot t ht
      · change q.variables[t.edge.2]![axis]! = color
        simpa [hm,hc] using hs
    change ((color != s.labels.1[axis]! || hintVector p.keys (s :: rest) x
      (fun t => !t.mask[axis]!) == gamma[i]!) &&
      (color != s.labels.2[axis]! || List.zipWith (·+·) gamma[i]!
        (hintVector p.keys (s :: rest) x (fun t => t.mask[axis]!)) == eta[i]!)) =
      ((color != s.labels.1[axis]! || hintVector p.keys (s :: rest) y
        (fun t => !t.mask[axis]!) == gamma[i]!) &&
      (color != s.labels.2[axis]! || List.zipWith (·+·) gamma[i]!
        (hintVector p.keys (s :: rest) y (fun t => t.mask[axis]!)) == eta[i]!))
    have bypass (c : Nat) (hne : color ≠ c) : (color != c) = true := by
      have hbeq : (color == c) = false :=
        Bool.eq_false_iff.mpr (fun he => hne (beq_iff_eq.mp he))
      change Bool.not (color == c) = true
      rw [hbeq]
      rfl
    by_cases hleft : color = s.labels.1[axis]!
    · rw [hl hleft]
      by_cases hright : color = s.labels.2[axis]!
      · rw [hr hright]
      · simp only [bypass _ hright, Bool.true_or]
    · simp only [bypass _ hleft, Bool.true_or]
      by_cases hright : color = s.labels.2[axis]!
      · rw [hr hright]
      · simp only [bypass _ hright, Bool.true_or]

theorem scheduledChecks_depend_only_on_cluster (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    ∀ eta gamma axis color x y,
      axis < s.width → color < s.colors → clusterAgree s axis color x y →
      s.localChecks eta gamma axis color x = s.localChecks eta gamma axis color y := by
  dsimp only
  intro eta gamma axis color x y haxis _ hc
  by_cases hsmall : n < paddingThreshold g (universalK (4*b))
  · simp [scheduledPrepared,hsmall,preparedView,direct_checks]
  · have hlarge : scheduledPrepared a b g n f =
      prepare (place g (universalK (4*b)) n (f.map (List.map Prod.fst))) (universalD a (4*b)) f := by
        simp [scheduledPrepared,hsmall]
    rw [hlarge] at haxis hc ⊢
    exact place_checks_congr g (universalK (4*b)) n (universalD a (4*b)) f hg
      (scheduled_k_pos b (by omega)) hv eta gamma axis color haxis x y hc

#print axioms hintVector_side_congr
#print axioms place_checks_congr
#print axioms scheduledChecks_depend_only_on_cluster

end GIR.Geography
