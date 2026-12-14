import GIR.Algebra.PackedInterpretation
import GIR.Algebra.PackedBlocks
import GIR.Algebra.ListCoefficients

/-! Exact bridge between the canonical physical ownership table and the
guarded radix layout. The executable performs one integer multiplication;
the Cartesian product appears only in the correctness specification. -/
namespace GIR.Algebra.PackedInteger
open OwnershipQuotient (decode decode_valid decode_index index_decode
  index cellProduct combine project project_idem project_index_lt
  listConvolve listTable listConvolve_correct listConvolve_length cellSum
  cellSum_congr read convolve)

abbrev denseCells := OwnershipQuotient.cells

/-- The existing table is high-to-low; guard ranks are low-to-high.
The active digit is never saturated. -/
def denseGuardIndex (c a i : Nat) : Nat :=
  rank (guardRadix c) (a+1) (decode c a i)

theorem denseGuardIndex_lt (c a i : Nat) (hi : i < denseCells c a) :
    denseGuardIndex c a i < guardCells c a :=
  key_rank_lt c a _ (project_key c a _ _ (decode_valid c a i hi))

theorem denseGuardIndex_injective (c a i j : Nat)
    (hi : i < denseCells c a) (hj : j < denseCells c a)
    (h : denseGuardIndex c a i = denseGuardIndex c a j) : i = j := by
  have he := congrArg (unrank (guardRadix c) a) h
  change unrank (guardRadix c) a (rank (guardRadix c) (a+1) (decode c a i)) =
    unrank (guardRadix c) a (rank (guardRadix c) (a+1) (decode c a j)) at he
  rw [key_unrank c a _ (project_key c a _ _ (decode_valid c a i hi)),
    key_unrank c a _ (project_key c a _ _ (decode_valid c a j hj))] at he
  simpa only [index_decode c a i hi, index_decode c a j hj] using
    congrArg (index c a) he

/-- A guard-rank pair is routed to precisely the original dense cell,
including the rejected active-coordinate case. -/
theorem denseGuard_pair (c a i j k : Nat)
    (hi : i < denseCells c a) (hj : j < denseCells c a)
    (hk : k < denseCells c a) :
    guardRankTarget c a (denseGuardIndex c a i + denseGuardIndex c a j) =
      some (denseGuardIndex c a k) ↔ cellProduct c a i j = some k := by
  unfold denseGuardIndex
  rw [guardRankTarget_pair c a _ _
    (project_key c a _ _ (decode_valid c a i hi))
    (project_key c a _ _ (decode_valid c a j hj))]
  unfold cellProduct
  cases hp : combine c a (decode c a i) (decode c a j) with
  | none => simp
  | some e =>
    have h : project c a (List.zipWith (·+·) (decode c a i) (decode c a j)) =
        some e := hp
    have he := project_idem c a _ _ h
    have ht := project_index_lt c a _ _ h
    have hr : denseGuardIndex c a (index c a e) =
        rank (guardRadix c) (a+1) e := by
      unfold denseGuardIndex
      rw [decode_index c a e he]
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro h'
      apply denseGuardIndex_injective c a _ _ ht hk
      rw [hr]
      exact h'
    · intro h'
      rw [← h', decode_index c a e he]

/-- Enumerate each actual dense input coefficient once, in guard rank
coordinates. No sparse polynomial pair expansion is performed. -/
def denseRanked (c a : Nat) (xs : List Int) : RankedTerms :=
  (List.range xs.length).map fun i => (denseGuardIndex c a i, xs.getD i 0)

/-- A common observation of the existing ranked product specification. -/
private theorem rankProduct_observe (w : Nat → Int → Int) (xs ys : RankedTerms) :
    ((rankProduct xs ys).map fun t => w t.1 t.2).sum =
      (xs.map fun t => (ys.map fun u => w (t.1+u.1) (t.2*u.2)).sum).sum := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change ((rankRow t ys ++ rankProduct xs ys).map fun u => w u.1 u.2).sum =
      (ys.map fun u => w (t.1+u.1) (t.2*u.2)).sum +
        (xs.map fun t => (ys.map fun u => w (t.1+u.1) (t.2*u.2)).sum).sum
    rw [List.map_append, List.sum_append, ih]
    simp only [rankRow, List.map_map, Function.comp_def]

private theorem sum_range_cellSum (n : Nat) (f : Nat → Int) :
    ((List.range n).map f).sum = cellSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, cellSum]
                 simp

/-- Compute the full guard allocation, with a carry-free half-base selected
from the actual unsigned input masses. High ranks above the active cutoff
are deliberately discarded by the centered unpacking. -/
def denseRawProduct (c a : Nat) (left right : List Int) : List Int :=
  let xs := denseRanked c a left
  let ys := denseRanked c a right
  let H : Int := (mass xs * mass ys + 1 : Nat)
  packedProduct H (guardCells c a) (encodeTerms (2*H) xs) (encodeTerms (2*H) ys)

theorem denseRawProduct_length (c a : Nat) (left right : List Int) :
    (denseRawProduct c a left right).length = guardCells c a := by
  unfold denseRawProduct packedProduct
  apply unpack_size

/-- Sequential guard reduction and one output gather in the original
dense order. The only product of coefficients is the packed integer
multiplication. The compiler-side allocation certificate is separate. -/
def densePackedConvolve (c a : Nat) (left right : List Int) : List Int :=
  let ds := blockReduce c (List.replicate a false) (denseRawProduct c a left right)
  (List.range (denseCells c a)).map fun i => ds.getD (denseGuardIndex c a i) 0

theorem densePackedConvolve_length (c a : Nat) (left right : List Int) :
    (densePackedConvolve c a left right).length = denseCells c a := by
  simp [densePackedConvolve]

/-- Coefficientwise equality with the canonical bounded table product.
The only hypotheses are the physical lengths and the output index. -/
theorem densePackedConvolve_read (c a : Nat) (left right : List Int)
    (hl : left.length = denseCells c a) (hr : right.length = denseCells c a)
    (k : Nat) (hk : k < denseCells c a) :
    (densePackedConvolve c a left right).getD k 0 =
      convolve c a (listTable c a left) (listTable c a right) ⟨k,hk⟩ := by
  let xs := denseRanked c a left
  let ys := denseRanked c a right
  let H : Int := (mass xs * mass ys + 1 : Nat)
  let g := denseGuardIndex c a k
  have hg : g < guardCells c a := denseGuardIndex_lt c a k hk
  have hH : 0 < H := by
    change (0 : Int) < (mass xs * mass ys + 1 : Nat)
    exact_mod_cast Nat.zero_lt_succ (mass xs * mass ys)
  have hd : ∀ d ∈ coefficients (guardCells c a) (rankProduct xs ys), -H ≤ d ∧ d < H := by
    intro d hm
    have h := coefficients_bound (guardCells c a) (rankProduct xs ys) d hm
    rw [mass_product] at h
    exact signed_bound_of_mass H d (by
      change (d.natAbs : Int) < (mass xs * mass ys + 1 : Nat)
      exact_mod_cast Nat.lt_succ_of_le h)
  have hread := guarded_product_read H c a xs ys g hg hH hd
  rw [rankedObserve_guard] at hread
  change _ = ((rankProduct xs ys).map fun t =>
    if guardRankTarget c a t.1 = some g then t.2 else 0).sum at hread
  rw [rankProduct_observe (fun i v => if guardRankTarget c a i = some g then v else 0)] at hread
  unfold densePackedConvolve
  have hmap : k < ((List.range (denseCells c a)).map fun i =>
      (blockReduce c (List.replicate a false) (denseRawProduct c a left right)).getD
        (denseGuardIndex c a i) 0).length := by simpa using hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmap]
  simp only [Option.getD_some, List.getElem_map, List.getElem_range]
  rw [blockReduce_eq c (List.replicate a false) _ (by
    simp only [List.length_replicate, denseRawProduct_length])]
  simp only [List.length_replicate]
  change (guardFold c a (denseRawProduct c a left right)).toList.getD g 0 = _
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]
  change guardRead (guardFold c a (packedProduct H (guardCells c a)
    (encodeTerms (2*H) xs) (encodeTerms (2*H) ys))) g = _
  rw [hread]
  simp only [xs, ys, denseRanked, List.map_map, Function.comp_def]
  rw [sum_range_cellSum, hl]
  unfold convolve
  apply cellSum_congr
  intro i hi
  rw [sum_range_cellSum, hr]
  rw [show OwnershipQuotient.read c a (listTable c a left) i = left.getD i 0 by
    simp [OwnershipQuotient.read, listTable, hi]]
  rw [← OwnershipQuotient.cellSum_mul_left]
  apply cellSum_congr
  intro j hj
  rw [show OwnershipQuotient.read c a (listTable c a right) j = right.getD j 0 by
    simp [OwnershipQuotient.read, listTable, hj]]
  change (if guardRankTarget c a (denseGuardIndex c a i + denseGuardIndex c a j) =
    some (denseGuardIndex c a k) then left.getD i 0 * right.getD j 0 else 0) = _
  have he := denseGuard_pair c a i j k hi hj hk
  by_cases hh : cellProduct c a i j = some k
  · simp [hh, he.mpr hh]
  · have hn := mt he.mp hh
    simp [hh, hn]

/-- The new packed multiplication returns the identical physical list,
not just an equal scalar ownership sum. -/
theorem densePackedConvolve_eq (c a : Nat) (left right : List Int)
    (hl : left.length = denseCells c a) (hr : right.length = denseCells c a) :
    densePackedConvolve c a left right = listConvolve c a left right := by
  apply List.ext_getElem
  · rw [densePackedConvolve_length, listConvolve_length, hl]
  · intro k hk hk'
    have h : k < denseCells c a := by
      simpa only [densePackedConvolve_length] using hk
    have he := densePackedConvolve_read c a left right hl hr k h
    have hc := congrFun (listConvolve_correct c a left right hl hr) ⟨k,h⟩
    change (listConvolve c a left right).getD k 0 = _ at hc
    rw [← hc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at he
    exact he

#print axioms denseGuard_pair
#print axioms densePackedConvolve_read
#print axioms densePackedConvolve_eq
end GIR.Algebra.PackedInteger
