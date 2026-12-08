import GIR.Counting.AxisIndependentPolynomial

/-! Boolean semantics of the common marked reference. The count
specification enumerates assignments solely in the proof, never in countWithScheme. -/
namespace GIR.Counting
open GIR.RobustRetrieval MarkedExpansion ClusterEnumeration

/-- The literal truth value in the ordinary finite CNF semantics. -/
def satisfiesCNF (f : Formula) (x : Nat → Bool) : Bool :=
  f.all fun row => row.any fun l => x l.1 == l.2

def modelCount (n : Nat) (f : Formula) : Nat :=
  ((words n).filter fun w => f.all fun row => row.any fun l => w[l.1]! == l.2).length

private theorem atOne_neg_exact (p : Poly) : atOne (neg p) = -atOne p := by
  simpa [atOne,observe] using observe_neg (fun _ => 1) p

private theorem markedUnsatisfied_atOne (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (a : Nat) (ha : a < s.width)
    (i : I) (hi : i ∈ s.incidences) (x : Nat → Bool) :
    atOne (markedUnsatisfied s (s.advice x) a i x) =
      if x (s.edge i).2 == s.positive i then 0 else 1 := by
  have hd := h.exactDecode x i hi a ha
  have he : atOne (markedDecoder s (s.advice x) a i x) =
      (if x (s.edge i).2 then 1 else 0) := by
    rw [markedDecoder,add_atOne]
    exact hd
  cases hp : s.positive i <;> cases hx : x (s.edge i).2 <;>
    simp [markedUnsatisfied,hp,hx,add_atOne,scalar_atOne,atOne_neg_exact,he]

private theorem bool_product (xs : List α) (p : α → Bool) :
    (xs.map fun t => if p t then (1 : Int) else 0).prod =
      if xs.all p then 1 else 0 := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    cases hp : p t <;> simp [hp,ih]

/-- The signed incidence permutation induces exact row-literal membership.
The original permutation, not just this Boolean corollary, is used in the
coefficient-level argument. -/
private theorem row_literal_membership (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (row : Nat) (hr : row < f.length)
    (l : Literal) :
    (∃ i ∈ rowIncidences s row, ((s.edge i).2,s.positive i) = l) ↔ l ∈ f[row]! := by
  have hp := h.incidenceCoverage
  constructor
  · rintro ⟨i,hi,he⟩
    have hf := List.mem_filter.mp hi
    have hrow : (s.edge i).1 = row := beq_iff_eq.mp hf.2
    have hm : (row,l.1,l.2) ∈ s.incidences.map (fun i =>
        ((s.edge i).1,(s.edge i).2,s.positive i)) := by
      refine List.mem_map.mpr ⟨i,hf.1,?_⟩
      rw [hrow]
      cases l
      cases he
      rfl
    have hm' := hp.mem_iff.mp hm
    obtain ⟨z,hz,hz'⟩ := List.mem_flatMap.mp hm'
    obtain ⟨v,hv,he'⟩ := List.mem_map.mp hz'
    have hidx := List.mem_zipIdx hz
    simp only [Nat.zero_add,Nat.sub_zero] at hidx
    have hzrow : z.2 = row := congrArg Prod.fst he'
    have hv' : v = l := congrArg Prod.snd he'
    rw [← hzrow, getElem!_pos f z.2 hidx.2.1, ← hidx.2.2, ← hv']
    exact hv
  · intro hl
    have hz : (f[row],row) ∈ f.zipIdx := by
      apply List.mem_zipIdx_iff_getElem?.mpr
      exact List.getElem?_eq_getElem hr
    have hm : (row,l.1,l.2) ∈ f.zipIdx.flatMap (fun (r,i) => r.map fun (j,b) => (i,j,b)) := by
      refine List.mem_flatMap.mpr ⟨(f[row],row),hz,?_⟩
      exact List.mem_map.mpr ⟨l,by simpa [getElem!_pos f row hr] using hl,by cases l; rfl⟩
    obtain ⟨i,hi,he⟩ := List.mem_map.mp (hp.mem_iff.mpr hm)
    exact ⟨i,List.mem_filter.mpr ⟨hi,beq_iff_eq.mpr (congrArg Prod.fst he)⟩,congrArg Prod.snd he⟩

private theorem row_truth (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (row : Nat) (hr : row < f.length)
    (x : Nat → Bool) :
    (rowIncidences s row).any (fun i => x (s.edge i).2 == s.positive i) =
      f[row]!.any (fun l => x l.1 == l.2) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨i,hi,ht⟩
    refine ⟨((s.edge i).2,s.positive i),?_ ,ht⟩
    exact (row_literal_membership s n cap f h row hr _).mp ⟨i,hi,rfl⟩
  · rintro ⟨l,hl,ht⟩
    obtain ⟨i,hi,he⟩ := (row_literal_membership s n cap f h row hr l).mpr hl
    exact ⟨i,hi,by simpa [← he] using ht⟩

private theorem markedClause_atOne (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (a row : Nat) (ha : a < s.width)
    (hr : row < f.length) (x : Nat → Bool) :
    atOne (schemeMarkedClause s (s.advice x) a row x) =
      if f[row]!.any (fun l => x l.1 == l.2) then 1 else 0 := by
  unfold schemeMarkedClause
  rw [add_atOne,scalar_atOne,atOne_neg_exact,product_atOne,List.map_map]
  have he : ((rowIncidences s row).map (atOne ∘ fun i => markedUnsatisfied s (s.advice x) a i x)) =
      (rowIncidences s row).map (fun i => if !(x (s.edge i).2 == s.positive i) then (1 : Int) else 0) := by
    apply List.map_congr_left
    intro i hi
    change atOne (markedUnsatisfied s (s.advice x) a i x) = _
    rw [markedUnsatisfied_atOne s n cap f h a ha i (List.mem_filter.mp hi).1 x]
    cases (x (s.edge i).2 == s.positive i) <;> rfl
  rw [he,bool_product,← List.not_any_eq_all_not, row_truth s n cap f h row hr x]
  cases f[row]!.any (fun l => x l.1 == l.2) <;> decide

private theorem range_map_get (xs : List α) [Inhabited α] :
    (List.range xs.length).map (fun j => xs[j]!) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range,getElem!_pos xs i hj]

/-- Genuine advice decodes every literal exactly, so evaluation at one
returns the 0/1 CNF satisfaction indicator, including empty clauses. -/
theorem markedReference_atOne_eq_satisfactionIndicator (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (a : Nat) (ha : a < s.width) (x : Nat → Bool) :
    atOne (schemeMarkedReference s (s.advice x) a x) =
      if satisfiesCNF f x then 1 else 0 := by
  unfold schemeMarkedReference
  rw [product_atOne,List.map_map,h.dimensions.2]
  have he : ((List.range f.length).map (atOne ∘ fun row =>
      schemeMarkedClause s (s.advice x) a row x)) =
      (List.range f.length).map (fun row => if f[row]!.any (fun l => x l.1 == l.2)
        then (1 : Int) else 0) := by
    apply List.map_congr_left
    intro row hr
    exact markedClause_atOne s n cap f h a row ha (List.mem_range.mp hr) x
  rw [he,bool_product]
  unfold satisfiesCNF
  have hh := congrArg (fun rows : Formula => rows.all (fun row => row.any (fun l => x l.1 == l.2))) (range_map_get f)
  rw [List.all_map] at hh
  exact congrArg (fun b : Bool => if b then (1 : Int) else 0) hh

private theorem wordAssignment_at (s : Scheme I H) (w : Mask)
    (hw : w ∈ words s.variables.length) (j : Nat) (hj : j < s.variables.length) :
    wordAssignment s w j = w[j]! := by
  have he : (List.range s.variables.length).map (wordAssignment s w) = w :=
    readBits_roundtrip _ w List.nodup_range (by simpa using (mem_words _ _).mp hw)
  calc
    wordAssignment s w j = ((List.range s.variables.length).map (wordAssignment s w))[j]! :=
      (get_range_map _ _ _ hj).symm
    _ = w[j]! := by rw [he]

private theorem sum_filter_indicator (xs : List α) (p : α → Bool) :
    (xs.map fun v => if p v then (1 : Int) else 0).sum = ((xs.filter p).length : Int) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> simp [hp,ih] <;> omega

/-- Exact model count of the original finite CNF for the actual streamed
geographic counting computation, conditional only on its functional contract. -/
theorem countWithScheme_eq_modelCount (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) :
    countWithScheme s cap = (modelCount n f : Int) := by
  rw [countWithScheme_eq_sum_markedReferenceAtOne s n cap f h]
  have hw : ∀ w ∈ words s.variables.length,
      satisfiesCNF f (wordAssignment s w) =
        f.all (fun row => row.any fun l => w[l.1]! == l.2) := by
    intro w hmem
    unfold satisfiesCNF
    have hindices : ∀ row ∈ f, ∀ l ∈ row, l.1 < s.variables.length := by
      intro row hr l hl
      obtain ⟨r,hrr,hr'⟩ := List.mem_iff_getElem.mp hr
      have hrl : l ∈ f[r]! := by simpa [getElem!_pos f r hrr,hr'] using hl
      obtain ⟨i,hi,he⟩ := (row_literal_membership s n cap f h r hrr l).mpr hrl
      rw [h.dimensions.1,← congrArg Prod.fst he]
      exact (h.endpoints i (List.mem_filter.mp hi).1).2
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.any_eq_true]
    constructor <;> intro hsat row hr
    · obtain ⟨l,hl,hval⟩ := hsat row hr
      exact ⟨l,hl,by rw [← wordAssignment_at s w hmem l.1 (hindices row hr l hl)]; exact hval⟩
    · obtain ⟨l,hl,hval⟩ := hsat row hr
      exact ⟨l,hl,by rw [wordAssignment_at s w hmem l.1 (hindices row hr l hl)]; exact hval⟩
  calc
    _ = ((words s.variables.length).map fun w =>
        if f.all (fun row => row.any fun l => w[l.1]! == l.2) then (1 : Int) else 0).sum := by
      congr 1
      apply List.map_congr_left
      intro w hmem
      rw [markedReference_atOne_eq_satisfactionIndicator s n cap f h 0 h.width_pos,hw w hmem]
    _ = _ := by
      rw [sum_filter_indicator,h.dimensions.1]
      rfl

theorem countWithScheme_nonnegative (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) : 0 ≤ countWithScheme s cap := by
  rw [countWithScheme_eq_modelCount s n cap f h]
  omega

theorem countWithScheme_toNat_eq_modelCount (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) :
    (countWithScheme s cap).toNat = modelCount n f := by
  rw [countWithScheme_eq_modelCount s n cap f h]
  simp

#print axioms markedReference_atOne_eq_satisfactionIndicator
#print axioms countWithScheme_eq_modelCount
#print axioms countWithScheme_nonnegative
#print axioms countWithScheme_toNat_eq_modelCount
end GIR.Counting
