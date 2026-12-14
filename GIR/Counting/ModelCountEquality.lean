import GIR.Counting.FunctionalContract
import GIR.CNF.Semantics

open GIR.Scheme

open GIR.Algebra

/-! Boolean semantics of the common marked reference. The count
specification enumerates assignments solely in the proof, never in countWithScheme. -/
namespace GIR.Counting
open GIR.RobustRetrieval MarkedExpansion ClusterEnumeration

private theorem commonMarkedUnsatisfied_atOne (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f)
    (i : I) (hi : i ∈ s.incidences) (x : Nat → Bool) :
    atOne (commonMarkedUnsatisfied s (s.advice x) i x) =
      if x (s.edge i).2 == s.positive i then 0 else 1 := by
  have he := exactCommonDecode_of_valid h x i hi
  cases hp : s.positive i <;> cases hx : x (s.edge i).2 <;>
    simp [commonMarkedUnsatisfied,hp,hx,add_atOne,scalar_atOne,neg_atOne,he]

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
private theorem row_literal_membership (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (row : Nat) (hr : row < f.length)
    (l : GIR.CNF.Literal) :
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

private theorem row_truth (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (row : Nat) (hr : row < f.length)
    (x : Nat → Bool) :
    (rowIncidences s row).any (fun i => x (s.edge i).2 == s.positive i) =
      f[row]!.any (fun l => x l.1 == l.2) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨i,hi,ht⟩
    exact ⟨((s.edge i).2,s.positive i),
      (row_literal_membership s n cap f h row hr _).mp ⟨i,hi,rfl⟩, ht⟩
  · rintro ⟨l,hl,ht⟩
    obtain ⟨i,hi,he⟩ := (row_literal_membership s n cap f h row hr l).mpr hl
    exact ⟨i,hi,by simpa [← he] using ht⟩

private theorem commonMarkedClause_atOne (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (row : Nat)
    (hr : row < f.length) (x : Nat → Bool) :
    atOne (commonMarkedClause s (s.advice x) row x) =
      if f[row]!.any (fun l => x l.1 == l.2) then 1 else 0 := by
  unfold commonMarkedClause
  rw [add_atOne,scalar_atOne,neg_atOne,product_atOne,List.map_map]
  have he : ((rowIncidences s row).map (atOne ∘ fun i => commonMarkedUnsatisfied s (s.advice x) i x)) =
      (rowIncidences s row).map (fun i => if !(x (s.edge i).2 == s.positive i) then (1 : Int) else 0) := by
    apply List.map_congr_left
    intro i hi
    change atOne (commonMarkedUnsatisfied s (s.advice x) i x) = _
    rw [commonMarkedUnsatisfied_atOne s n cap f h i (List.mem_filter.mp hi).1 x]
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
theorem markedReference_atOne_eq_satisfactionIndicator (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (x : Nat → Bool) :
    atOne (commonMarkedReference s (s.advice x) x) =
      if GIR.CNF.satisfiesCNF f x then 1 else 0 := by
  unfold commonMarkedReference
  rw [product_atOne,List.map_map,h.dimensions.2]
  have he : ((List.range f.length).map (atOne ∘ fun row =>
      commonMarkedClause s (s.advice x) row x)) =
      (List.range f.length).map (fun row => if f[row]!.any (fun l => x l.1 == l.2)
        then (1 : Int) else 0) := by
    apply List.map_congr_left
    intro row hr
    exact commonMarkedClause_atOne s n cap f h row (List.mem_range.mp hr) x
  rw [he,bool_product]
  unfold GIR.CNF.satisfiesCNF
  have hh := congrArg (fun rows : GIR.CNF.Formula => rows.all (fun row => row.any (fun l => x l.1 == l.2))) (range_map_get f)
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
  rw [← GIR.FiniteSums.sum_filter_map xs p (fun _ => (1 : Int))]
  simp [List.map_const',List.sum_replicate_int]

/-- Exact model count of the original finite CNF for the actual streamed
geographic counting computation, conditional only on its functional contract. -/
theorem countWithScheme_eq_modelCount (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) :
    countWithScheme s cap = (GIR.CNF.modelCount n f : Int) := by
  rw [countWithScheme_eq_sum_markedReferenceAtOne s n cap f h]
  have hw : ∀ w ∈ words s.variables.length,
      GIR.CNF.satisfiesCNF f (wordAssignment s w) =
        f.all (fun row => row.any fun l => w[l.1]! == l.2) := by
    intro w hmem
    have hindices : ∀ row ∈ f, ∀ l ∈ row, l.1 < s.variables.length := by
      intro row hr l hl
      obtain ⟨r,hrr,hr'⟩ := List.mem_iff_getElem.mp hr
      have hrl : l ∈ f[r]! := by simpa [getElem!_pos f r hrr,hr'] using hl
      obtain ⟨i,hi,he⟩ := (row_literal_membership s n cap f h r hrr l).mpr hrl
      rw [h.dimensions.1,← congrArg Prod.fst he]
      exact (h.endpoints i (List.mem_filter.mp hi).1).2
    change GIR.CNF.satisfiesCNF f (wordAssignment s w) =
      GIR.CNF.satisfiesCNF f (fun j => w[j]!)
    apply GIR.CNF.satisfiesCNF_congr
    intro v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    obtain ⟨row,hr,hlr⟩ := List.mem_flatten.mp hl
    exact wordAssignment_at s w hmem l.1 (hindices row hr l hlr)
  calc
    _ = ((words s.variables.length).map fun w =>
        if f.all (fun row => row.any fun l => w[l.1]! == l.2) then (1 : Int) else 0).sum := by
      congr 1
      apply List.map_congr_left
      intro w hmem
      rw [markedReference_atOne_eq_satisfactionIndicator s n cap f h,hw w hmem]
    _ = _ := by
      rw [sum_filter_indicator,h.dimensions.1]
      rfl

/-- The geographic algebraic interpretation computes the cardinality
of the same intrinsic model type used by the reductions. -/
theorem countWithScheme_eq_card_models (s : Scheme I H) (n cap : Nat)
    (f : GIR.CNF.Formula) (h : SchemeValid s n cap f) :
    countWithScheme s cap = (Fintype.card (GIR.CNF.Model n f) : Int) := by
  rw [countWithScheme_eq_modelCount s n cap f h, GIR.CNF.modelCount_eq_card]

/-- Corollary of the exact model-count identity: the signed count is nonnegative. -/
theorem countWithScheme_nonnegative (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) : 0 ≤ countWithScheme s cap := by
  rw [countWithScheme_eq_modelCount s n cap f h]
  omega

/-- Corollary of the exact model-count identity: conversion to Nat preserves the count. -/
theorem countWithScheme_toNat_eq_modelCount (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) :
    (countWithScheme s cap).toNat = GIR.CNF.modelCount n f := by
  simp [countWithScheme_eq_modelCount s n cap f h]

#print axioms markedReference_atOne_eq_satisfactionIndicator
#print axioms countWithScheme_eq_modelCount
#print axioms countWithScheme_eq_card_models
#print axioms countWithScheme_nonnegative
#print axioms countWithScheme_toNat_eq_modelCount
end GIR.Counting
