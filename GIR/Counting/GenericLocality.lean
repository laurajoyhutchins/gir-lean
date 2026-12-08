import GIR.Counting.SchemeCounter

open GIR.Scheme

open GIR.Algebra

/-! Local assignment coordinates and locality of the actual factors. -/
namespace GIR.Counting
open GIR.RobustRetrieval

/-- Exactly the assignment lookup used in clusterSum. -/
def readBits (js : List Nat) (bits : Mask) (j : Nat) : Bool :=
  (js.zip bits).any (fun (v,b) => v == j && b)

private theorem readBits_cons (i j : Nat) (js : List Nat) (b : Bool) (bits : Mask) :
    readBits (i::js) (b::bits) j = ((i == j && b) || readBits js bits j) := rfl

private theorem readBits_cons_ne (i j : Nat) (js : List Nat) (b : Bool) (bits : Mask)
    (h : i ≠ j) :
    readBits (i::js) (b::bits) j = readBits js bits j := by
  rw [readBits_cons]
  have hb : (i == j) = false := by simp [h]
  rw [hb]
  rfl

theorem readBits_missing (js : List Nat) (bits : Mask) (j : Nat) (h : j ∉ js) :
    readBits js bits j = false := by
  induction js generalizing bits with
  | nil => rfl
  | cons i js ih =>
    cases bits with
    | nil => rfl
    | cons b bits =>
      have hn : i ≠ j := fun he => h (by simp [he])
      rw [readBits_cons_ne _ _ _ _ _ hn]
      exact ih bits (fun hm => h (by simp [hm]))

theorem readBits_map (js : List Nat) (x : Nat → Bool) (j : Nat) (hj : j ∈ js) :
    readBits js (js.map x) j = x j := by
  induction js with
  | nil => simp at hj
  | cons i js ih =>
    simp only [List.map_cons]
    by_cases he : i = j
    · subst i
      rw [readBits_cons]
      by_cases hm : j ∈ js
      · rw [ih hm]
        cases x j <;> simp
      · rw [readBits_missing js (js.map x) j hm]
        simp
    · have hm : j ∈ js := by simpa [Ne.symm he] using hj
      rw [readBits_cons_ne _ _ _ _ _ he]
      exact ih hm

/-- Reading and re-encoding the actual local bit vector is lossless. -/
theorem readBits_roundtrip (js : List Nat) (bits : Mask)
    (hn : js.Nodup) (hl : bits.length = js.length) :
    js.map (readBits js bits) = bits := by
  induction js generalizing bits with
  | nil => cases bits <;> simp_all
  | cons j js ih =>
    cases bits with
    | nil => simp at hl
    | cons b bits =>
      have hn' := List.nodup_cons.mp hn
      have hlen : bits.length = js.length := by simpa using hl
      have he : (js.map (readBits (j::js) (b::bits))) =
          js.map (readBits js bits) := by
        apply List.map_congr_left
        intro i hi
        exact readBits_cons_ne j i js b bits (fun h => hn'.1 (h ▸ hi))
      have hhead : readBits (j::js) (b::bits) j = b := by
        rw [readBits_cons,readBits_missing js bits j hn'.1]
        simp
      rw [List.map_cons,hhead,he,ih bits hn'.2 hlen]

def schemeClusterVars (s : Scheme I H) (axis color : Nat) : List Nat :=
  (List.range s.variables.length).filter fun j =>
    s.variables[j]![axis]! == color

theorem schemeClusterVars_mem (s : Scheme I H) (axis color j : Nat) :
    j ∈ schemeClusterVars s axis color ↔
      j < s.variables.length ∧ s.variables[j]![axis]! = color := by
  simp [schemeClusterVars]

theorem schemeClusterVars_nodup (s : Scheme I H) (axis color : Nat) :
    (schemeClusterVars s axis color).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

def schemeSplitAssignment (s : Scheme I H) (axis : Nat) (x : Nat → Bool) (color : Nat) : Mask :=
  (schemeClusterVars s axis color).map x

def schemeJoinAssignment (s : Scheme I H) (axis : Nat) (bs : Nat → Mask) (j : Nat) : Bool :=
  let c := s.variables[j]![axis]!
  readBits (schemeClusterVars s axis c) (bs c) j

theorem schemeSplitAssignment_mem (s : Scheme I H) (axis color : Nat) (x : Nat → Bool) :
    schemeSplitAssignment s axis x color ∈ words (schemeClusterVars s axis color).length := by
  rw [mem_words]
  simp [schemeSplitAssignment]

theorem schemeJoin_split (s : Scheme I H) (axis j : Nat) (x : Nat → Bool)
    (hj : j < s.variables.length) :
    schemeJoinAssignment s axis (schemeSplitAssignment s axis x) j = x j := by
  unfold schemeJoinAssignment schemeSplitAssignment
  apply readBits_map
  exact (schemeClusterVars_mem _ _ _ _).mpr ⟨hj,rfl⟩

theorem schemeSplit_join (s : Scheme I H) (axis color : Nat) (bs : Nat → Mask)
    (hb : bs color ∈ words (schemeClusterVars s axis color).length) :
    schemeSplitAssignment s axis (schemeJoinAssignment s axis bs) color = bs color := by
  unfold schemeSplitAssignment
  have he : (schemeClusterVars s axis color).map (schemeJoinAssignment s axis bs) =
      (schemeClusterVars s axis color).map (readBits (schemeClusterVars s axis color) (bs color)) := by
    apply List.map_congr_left
    intro j hj
    have hc := (schemeClusterVars_mem _ _ _ _).mp hj
    unfold schemeJoinAssignment
    dsimp only
    rw [hc.2]
  rw [he]
  exact readBits_roundtrip _ _ (schemeClusterVars_nodup _ _ _) ((mem_words _ _).mp hb)

/-- Agreement is required only on the designated cluster. -/
def schemeAgreeOn (s : Scheme I H) (axis color : Nat) (x y : Nat → Bool) : Prop :=
  ∀ j, s.variables[j]![axis]! = color → x j = y j

theorem schemeLinearPart_congr (s : Scheme I H) (eta : H) (axis : Nat)
    (remote : Bool) (i : I) (x y : Nat → Bool)
    (h : ∀ t ∈ s.terms i, (t.degree[axis]! != 0) = remote → x t.varId = y t.varId) :
    schemeLinearPart s eta axis remote i x = schemeLinearPart s eta axis remote i y := by
  have aux (ts : List LinearTerm) (acc : Poly)
      (h : ∀ t ∈ ts, (t.degree[axis]! != 0) = remote → x t.varId = y t.varId) :
      ts.foldl (fun acc t =>
        if (t.degree[axis]! != 0) == remote && x t.varId then
          insertTerm t.degree t.coefficient acc else acc) acc =
      ts.foldl (fun acc t =>
        if (t.degree[axis]! != 0) == remote && y t.varId then
          insertTerm t.degree t.coefficient acc else acc) acc := by
    induction ts generalizing acc with
    | nil => rfl
    | cons t ts ih =>
      have ht : ∀ t ∈ ts, (t.degree[axis]! != 0) = remote → x t.varId = y t.varId :=
        fun t ht hr => h t (by simp [ht]) hr
      simp only [List.foldl_cons]
      by_cases hr : (t.degree[axis]! != 0) = remote
      · rw [h t (by simp) hr]
        exact ih _ ht
      · have he : ((t.degree[axis]! != 0) == remote) = false := by
          exact Bool.eq_false_iff.mpr (fun h => hr (beq_iff_eq.mp h))
        rw [he]
        exact ih acc ht
  unfold schemeLinearPart
  dsimp only
  exact aux _ _ h

/-- Exact equality, stronger than coefficient equivalence, on the
    reader's cluster whenever the marker coordinates are faithful. -/
theorem schemeLinearPart_local (s : Scheme I H) (eta : H) (axis : Nat)
    (i : I) (x y : Nat → Bool)
    (hm : ∀ t ∈ s.terms i, t.degree[axis]! = 0 ↔
      s.variables[t.varId]![axis]! = s.predicates[(s.edge i).1]![axis]!)
    (h : schemeAgreeOn s axis s.predicates[(s.edge i).1]![axis]! x y) :
    schemeLinearPart s eta axis false i x = schemeLinearPart s eta axis false i y := by
  apply schemeLinearPart_congr
  intro t ht hr
  apply h
  apply (hm t ht).mp
  simpa using hr

theorem schemeLinearPart_remote (s : Scheme I H) (eta : H) (axis : Nat)
    (i : I) (x y : Nat → Bool)
    (hm : ∀ t ∈ s.terms i, t.degree[axis]! = 0 ↔
      s.variables[t.varId]![axis]! = s.predicates[(s.edge i).1]![axis]!)
    (hs : ∀ t ∈ s.terms i,
      s.variables[t.varId]![axis]! = s.predicates[(s.edge i).1]![axis]! ∨
      s.variables[t.varId]![axis]! = s.variables[(s.edge i).2]![axis]!)
    (h : schemeAgreeOn s axis s.variables[(s.edge i).2]![axis]! x y) :
    schemeLinearPart s eta axis true i x = schemeLinearPart s eta axis true i y := by
  apply schemeLinearPart_congr
  intro t ht hr
  apply h
  rcases hs t ht with hlocal | hremote
  · have hz := (hm t ht).mpr hlocal
    simp [hz] at hr
  · exact hremote

theorem schemeClausePart_congr (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x y : Nat → Bool)
    (h : ∀ z ∈ selected, (s.edge z.1).1 = row →
      schemeLinearPart s eta axis false z.1 x = schemeLinearPart s eta axis false z.1 y) :
    schemeClausePart s eta axis row selected x = schemeClausePart s eta axis row selected y := by
  unfold schemeClausePart
  dsimp only
  have he : ((selected.filter fun e => (s.edge e.1).1 == row).map fun (i,b) =>
      if b then scalar (s.width) (if s.positive i then -1 else 1) else
        let l := schemeLinearPart s eta axis false i x
        if s.positive i then add (scalar (s.width) 1) (neg l) else l) =
      ((selected.filter fun e => (s.edge e.1).1 == row).map fun (i,b) =>
      if b then scalar (s.width) (if s.positive i then -1 else 1) else
        let l := schemeLinearPart s eta axis false i y
        if s.positive i then add (scalar (s.width) 1) (neg l) else l) := by
    apply List.map_congr_left
    rintro ⟨i,b⟩ hz
    have hh := List.mem_filter.mp hz
    have hl := h (i,b) hh.1 (beq_iff_eq.mp hh.2)
    change (if b then _ else if s.positive i then add _ (neg (schemeLinearPart s eta axis false i x))
        else schemeLinearPart s eta axis false i x) =
      (if b then _ else if s.positive i then add _ (neg (schemeLinearPart s eta axis false i y))
        else schemeLinearPart s eta axis false i y)
    rw [hl]
  rw [he]

#print axioms readBits_missing
#print axioms readBits_map
#print axioms readBits_roundtrip
#print axioms schemeClusterVars_mem
#print axioms schemeSplitAssignment_mem
#print axioms schemeJoin_split
#print axioms schemeSplit_join
#print axioms schemeLinearPart_congr
#print axioms schemeLinearPart_local
#print axioms schemeLinearPart_remote
#print axioms schemeClausePart_congr

end GIR.Counting
