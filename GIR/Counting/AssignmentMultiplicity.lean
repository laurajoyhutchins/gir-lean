import GIR.Counting.GenericLocality
import GIR.Scheme.Contract

/-! Exact local/global enumeration bijection, including empty clusters.
Proof-only enumeration, generalized to the abstract Scheme interface. -/
namespace GIR.Counting
open GIR.RobustRetrieval

namespace ClusterEnumeration

def choiceWords : List (List α) → List (List α)
  | [] => [[]]
  | dom::ds => dom.flatMap fun v => (choiceWords ds).map (v :: ·)

/-- Cartesian products over arbitrary finite domains, preserving list order and multiplicity. -/
abbrev cartesianChoices := @choiceWords

theorem mem_choiceWords_cons (dom : List α) (ds : List (List α)) (v : α)
    (w : List α) :
    v::w ∈ choiceWords (dom::ds) ↔ v ∈ dom ∧ w ∈ choiceWords ds := by
  constructor
  · intro h
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hm
    have h := List.cons.inj he
    exact ⟨h.1 ▸ hu,h.2 ▸ ht⟩
  · rintro ⟨hv,hw⟩
    exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨w,hw,rfl⟩⟩

theorem choiceWords_length (ds : List (List α)) (w : List α)
    (h : w ∈ choiceWords ds) : w.length = ds.length := by
  induction ds generalizing w with
  | nil =>
    have he : w = [] := by simpa [choiceWords] using h
    simp [he]
  | cons dom ds ih =>
    obtain ⟨v,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    simp [ih t ht]

private theorem nodup_cons_map (v : α) (ws : List (List α)) (h : ws.Nodup) :
    (ws.map (v :: ·)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp h).imp (fun hn he => hn (List.cons.inj he).2)

theorem choiceWords_nodup (ds : List (List α))
    (h : ∀ d ∈ ds, d.Nodup) : (choiceWords ds).Nodup := by
  induction ds with
  | nil => simp [choiceWords]
  | cons dom ds ih =>
    have hd := h dom (by simp)
    have ht := ih (fun d hd => h d (by simp [hd]))
    have aux (xs : List α) (hn : xs.Nodup) :
        (xs.flatMap fun v => (choiceWords ds).map (v :: ·)).Nodup := by
      induction xs with
      | nil => simp
      | cons v xs ihx =>
        rw [List.flatMap_cons,List.nodup_append]
        have hh := List.nodup_cons.mp hn
        refine ⟨nodup_cons_map v _ ht,ihx hh.2,?_⟩
        intro a ha b hb he
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hb
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
        exact hh.1 ((List.cons.inj he).1.symm ▸ hu)
    exact aux dom hd

theorem countP_single_of_nodup [BEq α] [LawfulBEq α] (xs : List α) (x : α)
    (hn : xs.Nodup) (hx : x ∈ xs) : xs.countP (fun y => y == x) = 1 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have h := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with he | ht
    · subst y
      have hz : ys.countP (fun y => y == x) = 0 := by
        apply List.countP_eq_zero.mpr
        intro z hz
        have hne : z ≠ x := fun he => h.1 (he ▸ hz)
        simp [hne]
      simp [hz]
    · have hne : y ≠ x := fun he => h.1 (he.symm ▸ ht)
      simp [hne,ih h.2 ht]

theorem schemeClusterColor_bound (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (axis j : Nat) (ha : axis < s.width)
    (hj : j < s.variables.length) : s.variables[j]![axis]! < s.colors := by
  have hm : s.variables[j]! ∈ s.variables := by
    rw [getElem!_pos s.variables j hj]
    exact List.getElem_mem hj
  have hv := h.addresses _ (List.mem_append_left _ hm)
  have hi : axis < (s.variables[j]!).length := by omega
  rw [getElem!_pos (s.variables[j]!) axis hi]
  exact hv.2 _ (List.getElem_mem hi)

theorem choiceWords_get {α : Type} [Inhabited α] (ds : List (List α))
    (w : List α) (hw : w ∈ choiceWords ds) (i : Nat) (hi : i < ds.length) :
    w[i]! ∈ ds[i]! := by
  induction ds generalizing w i with
  | nil => simp at hi
  | cons d ds ih =>
    cases w with
    | nil =>
      have h := choiceWords_length _ _ hw
      simp at h
    | cons v w =>
      have hh := (mem_choiceWords_cons d ds v w).mp hw
      cases i with
      | zero => simpa using hh.1
      | succ i =>
        simpa using ih w hh.2 i (by simpa using hi)

theorem choiceWords_map_mem (cs : List α) (dom : α → List β) (f : α → β)
    (h : ∀ c ∈ cs, f c ∈ dom c) :
    cs.map f ∈ choiceWords (cs.map dom) := by
  induction cs with
  | nil => simp [choiceWords]
  | cons c cs ih =>
    exact (mem_choiceWords_cons _ _ _ _).mpr
      ⟨h c (by simp),ih (fun v hv => h v (by simp [hv]))⟩

theorem get_range_map {α : Type} [Inhabited α] (n i : Nat) (f : Nat → α)
    (hi : i < n) : ((List.range n).map f)[i]! = f i := by
  have hm : i < ((List.range n).map f).length := by simpa using hi
  rw [getElem!_pos _ i hm,List.getElem_map,List.getElem_range]

/-- Domains in exactly the cluster order used by contract. -/
def assignmentDomains (s : Scheme I H) (axis : Nat) : List (List Mask) :=
  (List.range s.colors).map fun c => words (schemeClusterVars s axis c).length

def assignmentChoices (s : Scheme I H) (axis : Nat) : List (List Mask) :=
  choiceWords (assignmentDomains s axis)

def globalWord (s : Scheme I H) (x : Nat → Bool) : Mask :=
  (List.range s.variables.length).map x

def wordAssignment (s : Scheme I H) (w : Mask) : Nat → Bool :=
  readBits (List.range s.variables.length) w

def splitWord (s : Scheme I H) (axis : Nat) (w : Mask) : List Mask :=
  (List.range s.colors).map (schemeSplitAssignment s axis (wordAssignment s w))

def joinedWord (s : Scheme I H) (axis : Nat) (bs : List Mask) : Mask :=
  globalWord s (schemeJoinAssignment s axis (fun c => bs[c]!))

theorem assignmentChoices_length (s : Scheme I H) (axis : Nat) (bs : List Mask)
    (hb : bs ∈ assignmentChoices s axis) : bs.length = s.colors := by
  have h := choiceWords_length _ _ hb
  simpa [assignmentDomains] using h

theorem assignmentChoices_word (s : Scheme I H) (axis : Nat) (bs : List Mask)
    (hb : bs ∈ assignmentChoices s axis) (c : Nat) (hc : c < s.colors) :
    bs[c]! ∈ words (schemeClusterVars s axis c).length := by
  have hd : c < (assignmentDomains s axis).length := by
    simpa [assignmentDomains] using hc
  have hh := choiceWords_get (assignmentDomains s axis) bs hb c hd
  unfold assignmentDomains at hh
  rw [get_range_map _ _ _ hc] at hh
  exact hh

theorem assignmentChoices_nodup (s : Scheme I H) (axis : Nat) :
    (assignmentChoices s axis).Nodup := by
  apply choiceWords_nodup
  intro d hd
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hd
  exact words_nodup _

theorem splitWord_mem (s : Scheme I H) (axis : Nat) (w : Mask) :
    splitWord s axis w ∈ assignmentChoices s axis := by
  apply choiceWords_map_mem
  intro c _
  exact schemeSplitAssignment_mem s axis c (wordAssignment s w)

theorem joinedWord_mem (s : Scheme I H) (axis : Nat) (bs : List Mask) :
    joinedWord s axis bs ∈ words s.variables.length := by
  rw [mem_words]
  simp [joinedWord,globalWord]

/-- Every global coordinate survives a round trip through the actual
    cluster enumeration, using only the concrete finite-color receipt. -/
theorem joined_splitWord (s : Scheme I H) (n cap : Nat) (f : Formula) (h : SchemeValid s n cap f)
    (axis : Nat) (ha : axis < s.width) (w : Mask)
    (hw : w ∈ words s.variables.length) :
    joinedWord s axis (splitWord s axis w) = w := by
  let x := wordAssignment s w
  have he : joinedWord s axis (splitWord s axis w) = globalWord s x := by
    unfold joinedWord globalWord
    apply List.map_congr_left
    intro j hj
    have hidx := List.mem_range.mp hj
    have hc := schemeClusterColor_bound s n cap f h axis j ha hidx
    unfold schemeJoinAssignment splitWord
    dsimp only
    rw [get_range_map _ _ _ hc]
    change schemeJoinAssignment s axis (schemeSplitAssignment s axis x) j = x j
    exact schemeJoin_split s axis j x hidx
  rw [he]
  exact readBits_roundtrip _ _ List.nodup_range (by
    simpa using (mem_words _ _).mp hw)

/-- Every enumerated local tuple survives the reverse round trip. -/
theorem split_joinedWord (s : Scheme I H) (axis : Nat) (bs : List Mask)
    (hb : bs ∈ assignmentChoices s axis) :
    splitWord s axis (joinedWord s axis bs) = bs := by
  let x := schemeJoinAssignment s axis (fun c => bs[c]!)
  have he : splitWord s axis (joinedWord s axis bs) =
      (List.range s.colors).map (schemeSplitAssignment s axis x) := by
    unfold splitWord
    apply List.map_congr_left
    intro c _
    unfold schemeSplitAssignment wordAssignment joinedWord globalWord
    apply List.map_congr_left
    intro j hj
    have hi := (schemeClusterVars_mem s axis c j).mp hj
    exact readBits_map _ _ _ (List.mem_range.mpr hi.1)
  rw [he]
  have hl := assignmentChoices_length s axis bs hb
  apply List.ext_getElem (by simp [hl])
  intro c hc hc'
  have hcolor : c < s.colors := by simpa using hc
  rw [← getElem!_pos _ c hc, get_range_map _ _ _ hcolor,
    ← getElem!_pos bs c hc']
  exact schemeSplit_join s axis c (fun c => bs[c]!) (assignmentChoices_word s axis bs hb c hcolor)

private theorem nodup_map_inj (xs : List α) (f : α → β) (hn : xs.Nodup)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons]
    have hh := List.nodup_cons.mp hn
    refine ⟨?_,ih hh.2 (fun a ha b hb => hi a (by simp [ha]) b (by simp [hb]))⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    exact hh.1 ((hi y (by simp [hy]) x (by simp) he) ▸ hy)

theorem joinedWords_nodup (s : Scheme I H) (axis : Nat) :
    ((assignmentChoices s axis).map (joinedWord s axis)).Nodup := by
  apply nodup_map_inj _ _ (assignmentChoices_nodup s axis)
  intro a ha b hb he
  have h := congrArg (splitWord s axis) he
  rw [split_joinedWord s axis a ha,split_joinedWord s axis b hb] at h
  exact h

theorem joinedWords_mem (s : Scheme I H) (n cap : Nat) (f : Formula) (h : SchemeValid s n cap f)
    (axis : Nat) (ha : axis < s.width) (w : Mask) :
    w ∈ (assignmentChoices s axis).map (joinedWord s axis) ↔
      w ∈ words s.variables.length := by
  constructor
  · intro hw
    obtain ⟨bs,_,rfl⟩ := List.mem_map.mp hw
    exact joinedWord_mem s axis bs
  · intro hw
    exact List.mem_map.mpr ⟨splitWord s axis w,splitWord_mem s axis w,
      joined_splitWord s n cap f h axis ha w hw⟩

/-- Full enumeration equivalence, not just an equality of cardinalities.
    Every global word occurs exactly once in the joined tuple list. -/
theorem joinedAssignments_perm_variableWords (s : Scheme I H) (n cap : Nat) (f : Formula) (h : SchemeValid s n cap f)
    (axis : Nat) (ha : axis < s.width) :
    ((assignmentChoices s axis).map (joinedWord s axis)).Perm
      (words s.variables.length) := by
  apply List.perm_iff_count.mpr
  intro w
  rw [List.count_eq_countP,List.count_eq_countP]
  have hm := joinedWords_mem s n cap f h axis ha w
  by_cases hw : w ∈ words s.variables.length
  · rw [countP_single_of_nodup _ _ (joinedWords_nodup s axis) (hm.mpr hw),
      countP_single_of_nodup _ _ (words_nodup _) hw]
  · have hz (xs : List Mask) (hn : w ∉ xs) :
        xs.countP (fun v => v == w) = 0 := by
      apply List.countP_eq_zero.mpr
      intro v hv he
      exact hn ((beq_iff_eq.mp he) ▸ hv)
    rw [hz _ (fun ht => hw (hm.mp ht)),hz _ hw]

/-- Exact multiplicity on the declared global variable domain. -/
theorem joinedAssignments_perm_globalWords (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (axis : Nat) (ha : axis < s.width) :
    ((assignmentChoices s axis).map (joinedWord s axis)).Perm (words n) := by
  rw [← h.dimensions.1]
  exact joinedAssignments_perm_variableWords s n cap f h axis ha

#print axioms choiceWords_nodup
#print axioms assignmentChoices_word
#print axioms assignmentChoices_nodup
#print axioms joined_splitWord
#print axioms split_joinedWord
#print axioms joinedWords_nodup
#print axioms joinedWords_mem
#print axioms joinedAssignments_perm_variableWords
#print axioms joinedAssignments_perm_globalWords

/-- Compatibility names for concurrently developed milestone branches. -/
abbrev schemeAssignmentMultiplicity := @joinedAssignments_perm_globalWords
abbrev assignment_enumeration_perm := @joinedAssignments_perm_variableWords


end ClusterEnumeration
end GIR.Counting
