import GIR.SAT.AssignmentTransport
import GIR.CNF.Semantics
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

namespace GIR.SAT.Occurrence
open GIR.RobustRetrieval

/-- A finite reference enumeration of models, using the same words and
literal semantics as the independent counting oracle. -/
def models (n : Nat) (f : GIR.CNF.Formula) : List Mask :=
  (words n).filter fun w => satisfies (fun j => w[j]!) f

def freeVariables (n : Nat) (orig : List Nat) : List Nat :=
  (List.range n).filter fun v => !orig.contains v

theorem mem_freeVariables (n : Nat) (orig : List Nat) (v : Nat) :
    v ∈ freeVariables n orig ↔ v < n ∧ v ∉ orig := by
  simp [freeVariables, List.mem_filter]

private theorem eraseDups_nodup (l : List Nat) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | a :: l =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · simp [List.mem_eraseDups]
    · exact eraseDups_nodup (l.filter fun b => !b == a)
termination_by l.length
decreasing_by
  have := List.length_filter_le (fun b => !b == a) l
  simp; omega

private theorem filter_partition_length (p : Nat → Bool) (l : List Nat) :
    (l.filter p).length + (l.filter fun v => !p v).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h] <;> omega

theorem freeVariables_length (n : Nat) (orig : List Nat)
    (h : ∀ v ∈ orig, v < n) :
    (freeVariables n orig).length = n - orig.eraseDups.length := by
  let used := (List.range n).filter fun v => orig.contains v
  have hn : used.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  have hp : used.Perm orig.eraseDups := (List.perm_ext_iff_of_nodup hn (eraseDups_nodup orig)).mpr (by
    intro v
    simp only [used, List.mem_filter, List.mem_range, List.contains_iff_mem, List.mem_eraseDups]
    exact ⟨And.right, fun hv => ⟨h v hv, hv⟩⟩)
  have he := hp.length_eq
  have hs := filter_partition_length (fun v => orig.contains v) (List.range n)
  change used.length + (freeVariables n orig).length = (List.range n).length at hs
  simp only [List.length_range] at hs
  omega

theorem reduce_unused_exact (n : Nat) (f : GIR.CNF.Formula) (hv : validInput n f = true) :
    (freeVariables n (reduce n f).originals).length = (reduce n f).unused := by
  exact freeVariables_length n _ (validInput_originals_lt n f hv)

theorem words_length (k : Nat) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem unused_words_length (n : Nat) (f : GIR.CNF.Formula) (hv : validInput n f = true) :
    (words (freeVariables n (reduce n f).originals).length).length = 2^(reduce n f).unused := by
  rw [words_length, reduce_unused_exact n f hv]


private def encode (n : Nat) (x : Nat → Bool) : Mask := List.ofFn fun j : Fin n => x j.val
private def read (w : Mask) (j : Nat) : Bool := w[j]!

private theorem encode_length (n : Nat) (x : Nat → Bool) : (encode n x).length = n := by
  simp [encode]

private theorem read_encode (n : Nat) (x : Nat → Bool) (j : Nat) (hj : j < n) :
    read (encode n x) j = x j := by
  unfold read
  rw [getElem!_pos _ _ (by simpa [encode] using hj)]
  simp [encode]

private theorem word_ext (a b : Mask) (hl : a.length = b.length)
    (h : ∀ j, j < a.length → read a j = read b j) : a = b := by
  apply List.ext_getElem hl
  intro j ha hb
  have he := h j ha
  change a[j]! = b[j]! at he
  rw [getElem!_pos a j ha, getElem!_pos b j hb] at he
  exact he

private theorem satisfies_congr (f : GIR.CNF.Formula) (x y : Nat → Bool)
    (h : ∀ v ∈ f.flatten.map Prod.fst, x v = y v) : satisfies x f = satisfies y f :=
  GIR.CNF.satisfiesCNF_congr f x y h

private theorem mem_models (n : Nat) (f : GIR.CNF.Formula) (w : Mask) :
    w ∈ models n f ↔ w.length = n ∧ satisfies (read w) f = true := by
  unfold models read
  rw [List.mem_filter, mem_words]

private theorem reduce_vars_lt (n : Nat) (f : GIR.CNF.Formula) :
    ∀ v ∈ (reduce n f).formula.flatten.map Prod.fst, v < (reduce n f).n := by
  -- This is also needed by the later bounded-occurrence shape proof.
  intro v hv
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
  obtain ⟨row, hr, hlr⟩ := List.mem_flatten.mp hl
  rw [reduce_formula_copyGroups, List.mem_append] at hr
  rcases hr with hr | hr
  · -- Every numbered row literal uses an index below the flattened length.
    have aux : ∀ (f : GIR.CNF.Formula) i, ∀ row ∈ numberRows f i, ∀ l ∈ row,
        l.1 < i + f.flatten.length := by
      intro ff
      induction ff with
      | nil => simp [numberRows]
      | cons r rs ih =>
        intro i row hrow l hl
        simp only [numberRows, List.mem_cons] at hrow
        rcases hrow with rfl | hrow
        · obtain ⟨⟨lit,j⟩, hj, rfl⟩ := List.mem_map.mp hl
          obtain ⟨_, hj', _⟩ := List.mem_zipIdx hj
          simp only [Nat.zero_add] at hj'
          simp only [List.flatten_cons, List.length_append]
          omega
        · have h := ih (i+r.length) row hrow l hl
          simp only [List.flatten_cons, List.length_append]
          omega
    change l.1 < (f.flatten.map Prod.fst).length
    rw [List.length_map]
    simpa only [Nat.zero_add] using aux f 0 row hr l hlr
  · obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    have helper : ∀ ids : List Nat, ∀ row ∈ cycle ids, ∀ l ∈ row, l.1 ∈ ids := by
      intro ids
      cases ids with
      | nil => simp [cycle]
      | cons b bs =>
        cases bs with
        | nil => simp [cycle]
        | cons c cs =>
          intro row hr l hl
          obtain ⟨⟨j,k⟩, hjk, rfl⟩ := List.mem_map.mp hr
          have hleft := (List.of_mem_zip hjk).1
          have hright := (List.of_mem_zip hjk).2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact hleft
          · simpa [List.mem_append, or_comm, or_left_comm, or_assoc] using hright
    have hmem := helper _ row hr l hlr
    have hsome := (mem_copyGroup (reduce n f).originals a l.1).mp hmem
    obtain ⟨hidx, _⟩ := List.getElem?_eq_some_iff.mp hsome
    exact hidx


private def pack (n : Nat) (f : GIR.CNF.Formula) (w : Mask) : Mask × Mask :=
  let r := reduce n f
  (encode r.n (liftAssignment r.originals (read w)),
    (freeVariables n r.originals).map (read w))

private def combine (n : Nat) (orig : List Nat) (p : Mask × Mask) (v : Nat) : Bool :=
  if v ∈ orig then projectAssignment orig (read p.1) v
  else read p.2 ((freeVariables n orig).idxOf v)

private def unpack (n : Nat) (f : GIR.CNF.Formula) (p : Mask × Mask) : Mask :=
  encode n (combine n (reduce n f).originals p)

private theorem read_free_map (vs : List Nat) (w : Mask) (v : Nat) (hv : v ∈ vs) :
    read (vs.map (read w)) (vs.idxOf v) = read w v := by
  have hi := List.idxOf_lt_length_iff.mpr hv
  unfold read
  rw [getElem!_pos _ _ (by simpa only [List.length_map] using hi), List.getElem_map, List.getElem_idxOf hi]

private theorem free_idxOf_getElem (n : Nat) (orig : List Nat) (j : Nat)
    (hj : j < (freeVariables n orig).length) :
    (freeVariables n orig).idxOf (freeVariables n orig)[j] = j := by
  have hm := List.getElem_mem hj
  have hi := List.idxOf_lt_length_iff.mpr hm
  have hn : (freeVariables n orig).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  exact (List.Nodup.getElem_inj hn).mp (List.getElem_idxOf hi)

private theorem pack_mem (n : Nat) (f : GIR.CNF.Formula) (w : Mask)
    (hw : w ∈ models n f) :
    (pack n f w).1 ∈ models (reduce n f).n (reduce n f).formula ∧
    (pack n f w).2 ∈ words (freeVariables n (reduce n f).originals).length := by
  have hs := ((mem_models n f w).mp hw).2
  constructor
  · apply (mem_models _ _ _).mpr
    refine ⟨encode_length _ _, ?_⟩
    change satisfies (read (encode (reduce n f).n (liftAssignment (reduce n f).originals (read w)))) (reduce n f).formula = true
    rw [satisfies_congr _ _ (liftAssignment (reduce n f).originals (read w)) (fun v hv => read_encode _ _ v (reduce_vars_lt n f v hv)), lift_satisfies_reduce]
    exact hs
  · apply (mem_words _ _).mpr
    simp [pack]

private theorem unpack_mem (n : Nat) (f : GIR.CNF.Formula) (p : Mask × Mask)
    (hv : validInput n f = true) (hy : p.1 ∈ models (reduce n f).n (reduce n f).formula) :
    unpack n f p ∈ models n f := by
  have hp := project_satisfying_reduce n f (read p.1) hv ((mem_models _ _ _).mp hy).2
  apply (mem_models _ _ _).mpr
  refine ⟨encode_length _ _, ?_⟩
  rw [satisfies_congr _ _ (projectAssignment (reduce n f).originals (read p.1)) (by
    intro v hv'
    change v ∈ (reduce n f).originals at hv'
    change read (encode n (combine n (reduce n f).originals p)) v = _
    rw [read_encode _ _ v (validInput_originals_lt n f hv v hv')]
    simp [combine, hv'])]
  exact hp.1

private theorem unpack_pack (n : Nat) (f : GIR.CNF.Formula) (w : Mask)
    (_hv : validInput n f = true) (hw : w ∈ models n f) :
    unpack n f (pack n f w) = w := by
  have hlen := ((mem_models n f w).mp hw).1
  apply word_ext _ _ (by simp [unpack, encode_length, hlen])
  intro v hidx
  have hi : v < n := by simpa only [unpack, encode_length] using hidx
  unfold unpack
  rw [read_encode _ _ v hi]
  by_cases hused : v ∈ (reduce n f).originals
  · have hrep := representative_mem_copyGroup (reduce n f).originals v hused
    have hsome := (mem_copyGroup _ _ _).mp hrep
    obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hsome
    have hj' : (reduce n f).originals.findIdx (· == v) < (reduce n f).n := hj
    unfold combine projectAssignment
    simp only [hused, ↓reduceIte, pack]
    rw [read_encode _ _ _ hj']
    unfold liftAssignment
    rw [hsome]
    rfl
  · have hm : v ∈ freeVariables n (reduce n f).originals := (mem_freeVariables _ _ _).mpr ⟨hi,hused⟩
    simp only [combine, hused, ↓reduceIte, pack]
    exact read_free_map _ _ _ hm

private theorem pack_unpack (n : Nat) (f : GIR.CNF.Formula) (p : Mask × Mask)
    (hv : validInput n f = true) (hy : p.1 ∈ models (reduce n f).n (reduce n f).formula)
    (hz : p.2 ∈ words (freeVariables n (reduce n f).originals).length) :
    pack n f (unpack n f p) = p := by
  have hp := project_satisfying_reduce n f (read p.1) hv ((mem_models _ _ _).mp hy).2
  have hlen := ((mem_models _ _ _).mp hy).1
  have hzlen := (mem_words _ _).mp hz
  apply Prod.ext
  · apply word_ext _ _ (by simp [pack, encode_length, hlen])
    intro j hidx
    have hj : j < (reduce n f).n := by simpa only [pack, encode_length] using hidx
    change read (encode (reduce n f).n (liftAssignment (reduce n f).originals (read (unpack n f p)))) j = read p.1 j
    rw [read_encode _ _ j hj]
    have hj' : j < (reduce n f).originals.length := hj
    let v := (reduce n f).originals[j]
    have hval : (reduce n f).originals[j]? = some v := List.getElem?_eq_getElem hj'
    have hm : v ∈ (reduce n f).originals := List.getElem_mem hj'
    have hproj := hp.2 j hj
    simp only [liftAssignment, hval, Option.getD_some] at hproj ⊢
    unfold unpack
    rw [read_encode _ _ v (validInput_originals_lt n f hv v hm)]
    simpa [combine, hm] using hproj
  · apply word_ext _ _ (by simp [pack, hzlen])
    intro j hidx
    have hj : j < (freeVariables n (reduce n f).originals).length := by simpa only [pack, List.length_map] using hidx
    let vs := freeVariables n (reduce n f).originals
    let v := vs[j]
    have hm := (mem_freeVariables n (reduce n f).originals v).mp (List.getElem_mem hj)
    have hi := free_idxOf_getElem n (reduce n f).originals j hj
    change read (vs.map (read (unpack n f p))) j = read p.2 j
    unfold read at ⊢
    rw [getElem!_pos _ _ (by simpa only [List.length_map] using hj), List.getElem_map]
    change read (unpack n f p) v = read p.2 j
    unfold unpack
    rw [read_encode _ _ v hm.1]
    simp [combine, hm.2, v, vs, hi]


/-- Finite space of satisfying words. Membership entails both the ambient
dimension and satisfaction by `mem_models`. -/
abbrev ModelSpace (n : Nat) (f : GIR.CNF.Formula) :=
  GIR.ModelSpace.Enumerated (models n f)

/-- Finite space of all assignments on the free-variable coordinates. -/
abbrev FreeWordSpace (k : Nat) := GIR.ModelSpace.Enumerated (words k)

/-- Occurrence copying gives a genuine equivalence of finite model spaces,
not merely an equality of their counts. Its maps are the existing
constructive pack/unpack operations. -/
def occurrenceModelEquiv (n : Nat) (f : GIR.CNF.Formula)
    (hv : validInput n f = true) :
    ModelSpace n f ≃
      ModelSpace (reduce n f).n (reduce n f).formula ×
        FreeWordSpace (freeVariables n (reduce n f).originals).length where
  toFun w :=
    let h := pack_mem n f w.val (List.mem_toFinset.mp w.property)
    (⟨(pack n f w.val).1, List.mem_toFinset.mpr h.1⟩,
      ⟨(pack n f w.val).2, List.mem_toFinset.mpr h.2⟩)
  invFun p :=
    ⟨unpack n f (p.1.val, p.2.val),
      List.mem_toFinset.mpr
        (unpack_mem n f _ hv (List.mem_toFinset.mp p.1.property))⟩
  left_inv w := by
    apply Subtype.ext
    exact unpack_pack n f w.val hv (List.mem_toFinset.mp w.property)
  right_inv p := by
    have h := pack_unpack n f (p.1.val, p.2.val) hv
      (List.mem_toFinset.mp p.1.property) (List.mem_toFinset.mp p.2.property)
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst h)
    · exact Subtype.ext (congrArg Prod.snd h)

/-- The same occurrence bijection on the canonical intrinsic model
types, with independent unused-variable coordinates. -/
def occurrenceIndexedEquiv (n : Nat) (f : GIR.CNF.Formula)
    (hv : validInput n f = true) :
    GIR.CNF.Model n f ≃
      GIR.CNF.Model (reduce n f).n (reduce n f).formula ×
        GIR.ModelSpace.Assignment (freeVariables n (reduce n f).originals).length :=
  (GIR.CNF.modelEnumerationEquiv n f).trans
    ((occurrenceModelEquiv n f hv).trans
      (Equiv.prodCongr
        (GIR.CNF.modelEnumerationEquiv (reduce n f).n (reduce n f).formula).symm
        (GIR.ModelSpace.assignmentEnumerationEquiv
          (words (freeVariables n (reduce n f).originals).length) (mem_words _)).symm))

/-- The exact finite reference count follows from the product of model
spaces. No Cartesian-product enumeration or permutation proof is needed. -/
theorem models_length_eq_unusedFactor_mul_reducedLength (n : Nat) (f : GIR.CNF.Formula)
    (hv : validInput n f = true) :
    (models n f).length = 2^(reduce n f).unused *
      (models (reduce n f).n (reduce n f).formula).length := by
  have h := Fintype.card_congr (occurrenceIndexedEquiv n f hv)
  rw [Fintype.card_prod, ← GIR.CNF.modelCount_eq_card n f,
    ← GIR.CNF.modelCount_eq_card (reduce n f).n (reduce n f).formula] at h
  have hfree : Fintype.card (GIR.ModelSpace.Assignment
      (freeVariables n (reduce n f).originals).length) =
      2^(freeVariables n (reduce n f).originals).length := by
    change Fintype.card (Fin (freeVariables n (reduce n f).originals).length → Bool) = _
    rw [Fintype.card_pi_const, Fintype.card_bool]
  rw [hfree, reduce_unused_exact n f hv, Nat.mul_comm] at h
  exact h

#print axioms occurrenceIndexedEquiv
#print axioms occurrenceModelEquiv

#print axioms mem_freeVariables
#print axioms freeVariables_length
#print axioms reduce_unused_exact
#print axioms words_length
#print axioms unused_words_length
#print axioms models_length_eq_unusedFactor_mul_reducedLength
end GIR.SAT.Occurrence
