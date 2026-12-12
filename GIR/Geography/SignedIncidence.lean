import GIR.Geography.SchemeCorrespondence
import GIR.Geography.FiniteLocality

/-! Signed incidence conservation, including multiplicity. -/
namespace GIR.Geography
open GIR.RobustRetrieval

private theorem key_nodup [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,key_nodup _⟩
    intro h
    have h' := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
    simp at h'
termination_by xs.length
decreasing_by have h := List.length_filter_le (fun b => !b == x) xs; simp; omega

/-- Grouping by distinct, covering keys is a permutation, even if the
original list contains repeated elements. -/
theorem group_by_perm [BEq β] [LawfulBEq β] (key : α → β)
    (keys : List β) (xs : List α) (hn : keys.Nodup)
    (hc : ∀ x ∈ xs, key x ∈ keys) :
    (keys.flatMap fun k => xs.filter (fun x => key x == k)).Perm xs := by
  induction keys generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons x xs => exact False.elim (by simpa using hc x (by simp))
  | cons k ks ih =>
    have hk := List.nodup_cons.mp hn
    let rest := xs.filter (fun x => !(key x == k))
    have hcover : ∀ x ∈ rest, key x ∈ ks := by
      intro x hx
      have hf := List.mem_filter.mp hx
      have hm := hc x hf.1
      rcases List.mem_cons.mp hm with he | ht
      · simp [he] at hf
      · exact ht
    have htail : (ks.flatMap fun t => xs.filter (fun x => key x == t)) =
        (ks.flatMap fun t => rest.filter (fun x => key x == t)) := by
      have hmap : (ks.map fun t => xs.filter (fun x => key x == t)) =
          (ks.map fun t => rest.filter (fun x => key x == t)) := by
        apply List.map_congr_left
        intro t ht
        unfold rest
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases he : key x = t
        · have hne : t ≠ k := fun h => hk.1 (h ▸ ht)
          simp [he,hne]
        · simp [he]
      exact congrArg List.flatten hmap
    rw [List.flatMap_cons,htail]
    exact (List.Perm.append_left _ (ih rest hk.2 hcover)).trans
      (List.filter_append_perm (fun x => key x == k) xs)

theorem copies_flatten_perm (p : Placement) : (copies p).flatten.Perm p.slots := by
  exact group_by_perm copyKey (p.slots.map copyKey).eraseDups p.slots
    (key_nodup _) (fun s hs => List.mem_eraseDups.mpr (List.mem_map.mpr ⟨s,hs,rfl⟩))

abbrev SignedIncidence := Nat × Nat × Bool

def signedEdge (f : GIR.CNF.Formula) (e : Edge) : SignedIncidence :=
  (e.1,e.2,((f[e.1]!).find? (fun l => l.1 == e.2)).map Prod.snd |>.getD false)

def signedIncidence (i : Incidence) : SignedIncidence := (i.edge.1,i.edge.2,i.positive)

def signedFormula (f : GIR.CNF.Formula) : List SignedIncidence :=
  f.zipIdx.flatMap fun (row,r) => row.map fun (j,b) => (r,j,b)

private theorem prepared_signed_aux (p : Placement) (d : Nat) (f : GIR.CNF.Formula)
    (bs : List (List Slot)) (start : Nat) :
    ((bs.zipIdx start).flatMap (fun z => z.1.map (preparedSlot p d f z.2 z.1))).map
      signedIncidence = bs.flatten.map (fun s => signedEdge f s.edge) := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.zipIdx_cons,List.flatMap_cons,List.map_append,List.flatten_cons,
      List.map_map,ih]
    rfl

theorem prepared_signed_perm (p : Placement) (d : Nat) (f : GIR.CNF.Formula) :
    ((prepare p d f).incidences.map signedIncidence).Perm
      (p.slots.map (fun s => signedEdge f s.edge)) := by
  have h : (prepare p d f).incidences.map signedIncidence =
      (copies p).flatten.map (fun s => signedEdge f s.edge) :=
    prepared_signed_aux p d f (copies p) 0
  rw [h]
  exact (copies_flatten_perm p).map _

private theorem find_literal_unique (row : List GIR.CNF.Literal) (l : GIR.CNF.Literal)
    (hl : l ∈ row) (hn : (row.map Prod.fst).Nodup) :
    row.find? (fun z => z.1 == l.1) = some l := by
  induction row with
  | nil => simp at hl
  | cons a row ih =>
    have hn' := List.nodup_cons.mp (show (a.1 :: row.map Prod.fst).Nodup from hn)
    rcases List.mem_cons.mp hl with he | ht
    · subst l
      simp [List.find?]
    · have hne : a.1 ≠ l.1 := by
        intro he
        apply hn'.1
        exact List.mem_map.mpr ⟨l,ht,he.symm⟩
      have hb : (a.1 == l.1) = false := by simpa using hne
      simp [List.find?,hb,ih ht hn'.2]

private theorem unsigned_edges_aux (f : GIR.CNF.Formula) (start : Nat) :
    ((f.map (List.map Prod.fst)).zipIdx start).flatMap (fun z => z.1.map (fun j => (z.2,j))) =
      (f.zipIdx start).flatMap (fun z => z.1.map (fun l => (z.2,l.1))) := by
  induction f generalizing start with
  | nil => rfl
  | cons row f ih =>
    simp only [List.map_cons,List.zipIdx_cons,List.flatMap_cons,List.map_map,ih]
    rfl

theorem signed_edges_exact (n : Nat) (f : GIR.CNF.Formula)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    (edges (f.map (List.map Prod.fst))).map (signedEdge f) = signedFormula f := by
  unfold edges signedFormula
  rw [unsigned_edges_aux f 0, List.map_flatMap]
  have hmap : ((f.zipIdx).map (fun z =>
        (z.1.map (fun l => (z.2,l.1))).map (signedEdge f))) =
      ((f.zipIdx).map (fun z => z.1.map (fun l => (z.2,l.1,l.2)))) := by
    apply List.map_congr_left
    intro z hz
    have hrow := GIR.IndexedBlocks.map_get_of_mem_zipIdx f id z hz
    have hget : f[z.2]! = z.1 := by simpa using hrow.2.2
    have hn : (z.1.map Prod.fst).Nodup := by
      have hmem : z.1.map Prod.fst ∈ f.map (List.map Prod.fst) :=
        List.mem_map.mpr ⟨z.1,hrow.1,rfl⟩
      have hall := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hv).1 _ hmem
      have hh := (Bool.and_eq_true_iff.mp hall).1
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hh).2
    rw [List.map_map]
    apply List.map_congr_left
    intro l hl
    simp [Function.comp_def,signedEdge,hget,find_literal_unique _ _ hl hn]
  exact congrArg List.flatten hmap

theorem direct_signed_exact (g k n : Nat) (f : GIR.CNF.Formula) :
    ((directPrepared g k n f).incidences.map signedIncidence) = signedFormula f := by
  unfold directPrepared signedFormula
  dsimp only
  rw [List.map_flatMap]
  have hmap : ((f.zipIdx).map (fun z =>
      (z.1.map (fun l => (⟨(z.2,l.1),0,[],l.2,[⟨l.1,1,List.replicate (2*k) 0⟩]⟩ : Incidence))).map
        signedIncidence)) =
      ((f.zipIdx).map (fun z => z.1.map (fun l => (z.2,l.1,l.2)))) := by
    apply List.map_congr_left
    intro z _
    rw [List.map_map]
    rfl
  exact congrArg List.flatten hmap

theorem scheduledScheme_preserves_signedIncidences (a b g n : Nat) (f : GIR.CNF.Formula)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    (s.incidences.map fun i => ((s.edge i).1,(s.edge i).2,s.positive i)).Perm
      (f.zipIdx.flatMap fun (row,r) => row.map fun (j,b) => (r,j,b)) := by
  dsimp only
  change ((scheduledPrepared a b g n f).incidences.map signedIncidence).Perm (signedFormula f)
  by_cases hsmall : n < paddingThreshold g (universalK (4*b))
  · have hp : scheduledPrepared a b g n f = directPrepared g (universalK (4*b)) n f := by
      simp [scheduledPrepared,hsmall]
    rw [hp,direct_signed_exact]
  · let p := place g (universalK (4*b)) n (f.map (List.map Prod.fst))
    let d := universalD a (4*b)
    have hp : scheduledPrepared a b g n f = prepare p d f := by simp [scheduledPrepared,hsmall,p,d]
    rw [hp]
    have h := prepared_signed_perm p d f
    have he : (p.slots.map (fun s => signedEdge f s.edge)) =
        (edges (f.map (List.map Prod.fst))).map (signedEdge f) := by
      rw [← place_edges g (universalK (4*b)) n (f.map (List.map Prod.fst)),List.map_map]
      rfl
    rw [he,signed_edges_exact n f hv] at h
    exact h

#print axioms group_by_perm
#print axioms copies_flatten_perm
#print axioms prepared_signed_perm
#print axioms signed_edges_exact
#print axioms direct_signed_exact
#print axioms scheduledScheme_preserves_signedIncidences

end GIR.Geography
