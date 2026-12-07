import GIR.Counting.GenericLocality
import GIR.Scheme.Contract

/-! Exact finite assignment correspondence for the generic cluster contraction.
The Cartesian list is a proof specification, not a fast-path computation. -/
namespace GIR.Counting
open GIR.RobustRetrieval

/-- A tuple in color order. Each coordinate uses the actual `words` domain.
An empty cluster has exactly one choice, the empty word. -/
def maskTuples : List Nat → List (List Mask)
  | [] => [[]]
  | n :: ns => (words n).flatMap fun b => (maskTuples ns).map (b :: ·)

theorem mem_maskTuples (ns : List Nat) (bs : List Mask) :
    bs ∈ maskTuples ns ↔ bs.map List.length = ns := by
  induction ns generalizing bs with
  | nil => cases bs <;> simp [maskTuples]
  | cons n ns ih =>
    cases bs with
    | nil => simp [maskTuples, List.mem_flatMap]
    | cons b bs =>
      constructor
      · intro h
        obtain ⟨v,hv,ht⟩ := List.mem_flatMap.mp h
        obtain ⟨vs,hvs,he⟩ := List.mem_map.mp ht
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        simp only [List.map_cons]
        rw [(mem_words _ _).mp hv, (ih _).mp hvs]
      · intro h
        simp only [List.map_cons] at h
        have he := List.cons.inj h
        apply List.mem_flatMap.mpr
        refine ⟨b,(mem_words _ _).mpr he.1,?_⟩
        exact List.mem_map.mpr ⟨bs,(ih _).mpr he.2,rfl⟩

private theorem prependChoices_nodup (dom : List Mask) (ts : List (List Mask))
    (hd : dom.Nodup) (ht : ts.Nodup) :
    (dom.flatMap fun b => ts.map (b :: ·)).Nodup := by
  induction dom with
  | nil => simp
  | cons b dom ih =>
    have hb := List.nodup_cons.mp hd
    rw [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨?_,ih hb.2,?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp ht).imp
        (fun h he => h (List.cons.inj he).2)
    · intro a ha c hc he
      obtain ⟨tailA,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hc
      obtain ⟨cs,_,rfl⟩ := List.mem_map.mp hm
      exact hb.1 ((List.cons.inj he).1 ▸ hv)

theorem maskTuples_nodup (ns : List Nat) : (maskTuples ns).Nodup := by
  induction ns with
  | nil => decide
  | cons n ns ih =>
    exact prependChoices_nodup (words n) (maskTuples ns) (words_nodup n) ih

def schemeClusterSizes (s : Scheme I H) (axis : Nat) : List Nat :=
  (List.range s.colors).map fun color => (schemeClusterVars s axis color).length

def globalToTuple (s : Scheme I H) (axis : Nat) (bits : Mask) : List Mask :=
  (List.range s.colors).map fun c =>
    schemeSplitAssignment s axis (readBits (List.range s.variables.length) bits) c

def tupleToGlobal (s : Scheme I H) (axis : Nat) (bs : List Mask) : Mask :=
  (List.range s.variables.length).map (schemeJoinAssignment s axis fun c => bs[c]!)

private theorem range_map_get! [Inhabited α] (f : Nat → α) (n c : Nat) (hc : c < n) :
    ((List.range n).map f)[c]! = f c := by
  have h : c < ((List.range n).map f).length := by simpa using hc
  rw [getElem!_pos _ _ h]
  simp

private theorem map_get! [Inhabited α] [Inhabited β] (f : α → β) (xs : List α)
    (c : Nat) (hc : c < xs.length) : (xs.map f)[c]! = f xs[c]! := by
  have h : c < (xs.map f).length := by simpa using hc
  rw [getElem!_pos _ _ h, getElem!_pos _ _ hc]
  simp

theorem schemeClusterColor_bound (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (axis j : Nat) (ha : axis < s.width)
    (hj : j < s.variables.length) : s.variables[j]![axis]! < s.colors := by
  have hm : s.variables[j]! ∈ s.variables := by
    rw [getElem!_pos _ _ hj]
    exact List.getElem_mem hj
  have hv := h.addresses _ (List.mem_append_left _ hm)
  have hi : axis < (s.variables[j]!).length := by omega
  rw [getElem!_pos _ _ hi]
  exact hv.2 _ (List.getElem_mem hi)

theorem globalToTuple_mem (s : Scheme I H) (axis : Nat) (bits : Mask) :
    globalToTuple s axis bits ∈ maskTuples (schemeClusterSizes s axis) := by
  rw [mem_maskTuples]
  unfold globalToTuple schemeClusterSizes
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  simp [Function.comp_def, schemeSplitAssignment]

theorem tupleToGlobal_mem (s : Scheme I H) (axis : Nat) (bs : List Mask) :
    tupleToGlobal s axis bs ∈ words s.variables.length := by
  rw [mem_words]
  simp [tupleToGlobal]

theorem tuple_coordinate_mem (s : Scheme I H) (axis : Nat) (bs : List Mask)
    (hb : bs ∈ maskTuples (schemeClusterSizes s axis)) (c : Nat) (hc : c < s.colors) :
    bs[c]! ∈ words (schemeClusterVars s axis c).length := by
  have hs := (mem_maskTuples _ _).mp hb
  have hl : bs.length = s.colors := by
    have he := congrArg List.length hs
    simpa [schemeClusterSizes] using he
  have hbc : c < bs.length := by omega
  have he := congrArg (fun xs : List Nat => xs[c]!) hs
  rw [map_get! List.length bs c hbc] at he
  unfold schemeClusterSizes at he
  rw [range_map_get! _ _ _ hc] at he
  exact (mem_words _ _).mpr he

theorem tupleToGlobal_globalToTuple (s : Scheme I H) (axis : Nat) (bits : Mask)
    (hb : bits ∈ words s.variables.length)
    (hcolor : ∀ j < s.variables.length, s.variables[j]![axis]! < s.colors) :
    tupleToGlobal s axis (globalToTuple s axis bits) = bits := by
  unfold tupleToGlobal
  have he : (List.range s.variables.length).map
      (schemeJoinAssignment s axis fun c => (globalToTuple s axis bits)[c]!) =
      (List.range s.variables.length).map (readBits (List.range s.variables.length) bits) := by
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    unfold schemeJoinAssignment
    dsimp only
    rw [globalToTuple, range_map_get! _ _ _ (hcolor j hj')]
    exact schemeJoin_split s axis j (readBits (List.range s.variables.length) bits) hj'
  rw [he]
  exact readBits_roundtrip _ _ List.nodup_range (by simpa using (mem_words _ _).mp hb)

theorem globalToTuple_tupleToGlobal (s : Scheme I H) (axis : Nat) (bs : List Mask)
    (hb : bs ∈ maskTuples (schemeClusterSizes s axis)) :
    globalToTuple s axis (tupleToGlobal s axis bs) = bs := by
  have hs := (mem_maskTuples _ _).mp hb
  have hl : bs.length = s.colors := by
    have he := congrArg List.length hs
    simpa [schemeClusterSizes] using he
  apply List.ext_getElem
  · simp [globalToTuple, hl]
  · intro c h₁ h₂
    have hc : c < s.colors := by omega
    have he : schemeSplitAssignment s axis
        (readBits (List.range s.variables.length) (tupleToGlobal s axis bs)) c =
        schemeSplitAssignment s axis (schemeJoinAssignment s axis fun k => bs[k]!) c := by
      unfold schemeSplitAssignment
      apply List.map_congr_left
      intro j hj
      unfold tupleToGlobal
      apply readBits_map
      exact List.mem_range.mpr ((schemeClusterVars_mem _ _ _ _).mp hj).1
    have hr := schemeSplit_join s axis c (fun k => bs[k]!)
      (tuple_coordinate_mem s axis bs hb c hc)
    have hh := range_map_get! (fun k => schemeSplitAssignment s axis
        (readBits (List.range s.variables.length) (tupleToGlobal s axis bs)) k)
        s.colors c hc
    rw [he,hr] at hh
    change (globalToTuple s axis (tupleToGlobal s axis bs))[c]! = bs[c]! at hh
    rw [getElem!_pos _ _ h₁, getElem!_pos _ _ h₂] at hh
    exact hh

/-- Both enumerations are duplicate-free and the maps are mutually inverse.
This is stronger than an equality of cardinalities: every assignment has
one matching tuple, including when some or all clusters are empty. -/
theorem schemeAssignmentMultiplicity (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (axis : Nat) (ha : axis < s.width) :
    (words s.variables.length).Nodup ∧
    (maskTuples (schemeClusterSizes s axis)).Nodup ∧
    (∀ bits ∈ words s.variables.length,
      globalToTuple s axis bits ∈ maskTuples (schemeClusterSizes s axis) ∧
      tupleToGlobal s axis (globalToTuple s axis bits) = bits) ∧
    (∀ bs ∈ maskTuples (schemeClusterSizes s axis),
      tupleToGlobal s axis bs ∈ words s.variables.length ∧
      globalToTuple s axis (tupleToGlobal s axis bs) = bs) := by
  refine ⟨words_nodup _,maskTuples_nodup _,?_,?_⟩
  · intro bits hb
    exact ⟨globalToTuple_mem s axis bits,
      tupleToGlobal_globalToTuple s axis bits hb (fun j hj =>
        schemeClusterColor_bound s n cap f h axis j ha hj)⟩
  · intro bs hb
    exact ⟨tupleToGlobal_mem s axis bs,globalToTuple_tupleToGlobal s axis bs hb⟩

#print axioms mem_maskTuples
#print axioms maskTuples_nodup
#print axioms schemeAssignmentMultiplicity

end GIR.Counting
