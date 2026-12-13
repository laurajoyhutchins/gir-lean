import GIR.Algebra.BoundedCoefficients
import GIR.Algebra.DensePairUpdate
import GIR.Algebra.Interpretation

/-! Direct coefficient semantics for the compiler's signed list updates.
No array is used in the refinement. -/
namespace GIR.Algebra.OwnershipQuotient
open GIR.Algebra.DensePairUpdate

def listTable (c a : Nat) (xs : List Int) : Table c a := fun i => xs.getD i.val 0

def ListRefines (c a : Nat) (p : Poly) (xs : List Int) : Prop :=
  xs.length = cells c a ∧ listTable c a xs = dense c a p

theorem pair_length (o : Option Nat) (x y : Int) (xs : List Int) :
    (applyPair o x y xs).length = xs.length := by
  cases o <;> simp [applyPair]

theorem pair_read (o : Option Nat) (x y : Int) (xs : List Int) (k : Nat)
    (hk : k < xs.length) :
    (applyPair o x y xs).getD k 0 = xs.getD k 0 + (if o = some k then x*y else 0) := by
  rw [applyPair_eq_map]
  have h : k < (asMap o x y xs).length := by simpa [asMap] using hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  by_cases ho : o = some k <;> simp [asMap,hk,ho,List.getD_eq_getElem?_getD]

/-- A descending fold preserves shape and adds exactly its scalar charges. -/
theorem descending_list_read (step : List Int → Nat → List Int) (charge : Nat → Int)
    (k n : Nat) (xs : List Int) (hk : k < xs.length)
    (hs : ∀ s j, (step s j).length = s.length)
    (hr : ∀ s j, k < s.length → (step s j).getD k 0 = s.getD k 0 + charge j) :
    let out := (List.range n).reverse.foldl step xs
    out.length = xs.length ∧ out.getD k 0 = xs.getD k 0 + cellSum n charge := by
  induction n generalizing xs with
  | zero => simp [cellSum]
  | succ n ih =>
    simp only [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldl_cons,cellSum]
    have h := ih (step xs n) (by rw [hs]; exact hk)
    exact ⟨h.1.trans (hs _ _), by rw [h.2,hr _ _ hk]; omega⟩

def listRow (c a : Nat) (left right : List Int) (i : Nat) (acc : List Int) : List Int :=
  (List.range right.length).reverse.foldl
    (fun s j => applyPair (cellProduct c a i j) (left.getD i 0) (right.getD j 0) s) acc

def listConvolve (c a : Nat) (left right : List Int) : List Int :=
  (List.range left.length).reverse.foldl (fun s i => listRow c a left right i s)
    (left.map (fun _ => (0 : Int)))

theorem listRow_length (c a : Nat) (left right : List Int) (i : Nat) (acc : List Int) :
    (listRow c a left right i acc).length = acc.length :=
  GIR.foldl_preserves (fun s => s.length = acc.length) _ _ acc rfl
    (fun s _j _ h => (pair_length _ _ _ s).trans h)

theorem listConvolve_length (c a : Nat) (left right : List Int) :
    (listConvolve c a left right).length = left.length :=
  GIR.foldl_preserves (fun s => s.length = left.length) _ _ _ (by simp)
    (fun s i _ h => (listRow_length c a left right i s).trans h)

private theorem cellSum_mul_left (n : Nat) (z : Int) (f : Nat → Int) :
    cellSum n (fun i => z*f i) = z*cellSum n f := by
  induction n with
  | zero => simp [cellSum]
  | succ n ih => simp [cellSum,ih,Int.mul_add]

theorem listRow_read (c a : Nat) (left right : List Int) (i : Nat) (acc : List Int)
    (k : Nat) (hk : k < acc.length) :
    (listRow c a left right i acc).getD k 0 = acc.getD k 0 + left.getD i 0 *
      cellSum right.length (fun j => right.getD j 0 * (if cellProduct c a i j = some k then 1 else 0)) := by
  have h := descending_list_read
    (fun s j => applyPair (cellProduct c a i j) (left.getD i 0) (right.getD j 0) s)
    (fun j => left.getD i 0 * (right.getD j 0 * (if cellProduct c a i j = some k then 1 else 0)))
    k right.length acc hk (fun s j => pair_length _ _ _ s) (by
      intro s j hs
      rw [pair_read _ _ _ _ _ hs]
      split <;> simp_all)
  exact h.2.trans (by rw [cellSum_mul_left])

theorem listConvolve_correct (c a : Nat) (left right : List Int)
    (hl : left.length = cells c a) (hr : right.length = cells c a) :
    listTable c a (listConvolve c a left right) = convolve c a (listTable c a left) (listTable c a right) := by
  funext k
  have hk : k.val < (left.map (fun _ => (0 : Int))).length := by simp [hl]
  have h := descending_list_read (fun s i => listRow c a left right i s)
    (fun i => left.getD i 0 * cellSum right.length (fun j => right.getD j 0 *
      (if cellProduct c a i j = some k.val then 1 else 0))) k.val left.length _ hk
    (fun s i => listRow_length c a left right i s) (fun s i hs => listRow_read c a left right i s k.val hs)
  change (listConvolve c a left right).getD k.val 0 = _
  rw [show (listConvolve c a left right).getD k.val 0 = _ from h.2]
  have hz : (left.map (fun _ => (0:Int))).getD k.val 0 = 0 := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]; simp
  rw [hz,Int.zero_add,hl,hr]
  unfold convolve
  apply cellSum_congr
  intro i hi
  rw [show read c a (listTable c a left) i = left.getD i 0 by simp [read,hi,listTable]]
  congr 1
  apply cellSum_congr
  intro j hj
  simp [read,hj,listTable]

theorem list_zero_refines (c a : Nat) : ListRefines c a [] (List.replicate (cells c a) 0) := by
  refine ⟨by simp, ?_⟩
  funext k
  simp [listTable,dense,observe,List.getD_eq_getElem?_getD,k.isLt]

theorem list_insert_refines (c a : Nat) (e : Exponent) (z : Int) (p : Poly) (xs : List Int)
    (h : ListRefines c a p xs) :
    ListRefines c a (insertTerm e z p) (applyPair ((project c a e).map (index c a)) z 1 xs) := by
  refine ⟨(pair_length _ _ _ _).trans h.1, ?_⟩
  funext k
  change (applyPair _ z 1 xs).getD k.val 0 = dense c a (insertTerm e z p) k
  rw [pair_read _ _ _ _ _ (by rw [h.1]; exact k.isLt)]
  have he := congrFun h.2 k
  change xs.getD k.val 0 = dense c a p k at he
  rw [he]
  unfold dense
  rw [observe_insert]
  cases hp : project c a e with
  | none => simp [pull,hp]
  | some r => by_cases hr : index c a r = k.val <;> simp [pull,hp,hr] <;> omega

theorem list_add_refines (c a : Nat) (p q : Poly) (xs ys : List Int)
    (hp : ListRefines c a p xs) (hq : ListRefines c a q ys) :
    ListRefines c a (add p q) (List.zipWith (·+·) xs ys) := by
  refine ⟨by simp [hp.1,hq.1], ?_⟩
  funext k
  rw [dense_add]
  have hx : k.val < xs.length := by rw [hp.1]; exact k.isLt
  have hy : k.val < ys.length := by rw [hq.1]; exact k.isLt
  have hz : k.val < (List.zipWith (·+·) xs ys).length := by simp [hp.1,hq.1,k.isLt]
  change (List.zipWith (·+·) xs ys).getD k.val 0 = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hz]
  simp only [Option.getD_some,List.getElem_zipWith]
  rw [← hp.2,← hq.2]
  simp [listTable,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy]

theorem list_neg_refines (c a : Nat) (p : Poly) (xs : List Int) (h : ListRefines c a p xs) :
    ListRefines c a (neg p) (xs.map Int.neg) := by
  refine ⟨by simp [h.1], ?_⟩
  funext k
  rw [dense_neg,← h.2]
  have hx : k.val < xs.length := by rw [h.1]; exact k.isLt
  simp [listTable,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx]
  rfl

theorem list_mul_refines (c a : Nat) (p q : Poly) (xs ys : List Int)
    (hp : ListRefines c a p xs) (hq : ListRefines c a q ys) :
    ListRefines c a (mul p q) (listConvolve c a xs ys) :=
  ⟨(listConvolve_length c a xs ys).trans hp.1, by rw [listConvolve_correct c a xs ys hp.1 hq.1,hp.2,hq.2,dense_mul]⟩

private theorem cellSum_shift (n : Nat) (f : Nat → Int) :
    cellSum (n+1) f = f 0 + cellSum n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [cellSum]
  | succ n ih =>
    simp only [cellSum] at ih ⊢
    omega

/-- Reindex the existing coefficient summation as the actual suffix read.
The equality of lengths is essential; no zero padding is implicit. -/
private theorem cellSum_drop (xs : List Int) (b n : Nat)
    (h : xs.length = b+n) :
    cellSum n (fun i => xs.getD (b+i) 0) = (xs.drop b).sum := by
  induction xs generalizing b n with
  | nil =>
    have hb : b = 0 := by simp at h; omega
    have hn : n = 0 := by simp at h; omega
    subst b
    subst n
    rfl
  | cons x xs ih =>
    cases b with
    | zero =>
      cases n with
      | zero => simp at h
      | succ n =>
        have ht : xs.length = 0+n := by simp at h ⊢; omega
        rw [cellSum_shift]
        simpa [List.getD_eq_getElem?_getD] using
          congrArg (fun z : Int => x+z) (ih 0 n ht)
    | succ b =>
      have ht : xs.length = b+n := by simp at h; omega
      simpa [Nat.succ_add, List.getD_eq_getElem?_getD] using ih b n ht

/-- The physical suffix is exactly the owned quotient observation. -/
theorem list_owned (c a : Nat) (xs : List Int) (h : xs.length = cells c a) :
    (xs.drop (xs.length-(c+1))).sum = ownedTable c a (listTable c a xs) := by
  have hb := Nat.sub_add_cancel (cells_base_le c a)
  have hl : xs.length = cells c a - (c+1) + (c+1) := h.trans hb.symm
  rw [h, ← cellSum_drop xs _ _ hl]
  unfold ownedTable
  apply cellSum_congr
  intro i hi
  have hk : cells c a - (c+1) + i < cells c a := by omega
  simp [read,hk,listTable]

theorem list_owned_refines (c a : Nat) (p : Poly) (xs : List Int) (h : ListRefines c a p xs) :
    (xs.drop (xs.length-(c+1))).sum = ownedSum c a p := by
  rw [list_owned c a xs h.1,h.2,dense_owned]

#print axioms list_owned_refines
#print axioms listConvolve_correct
#print axioms list_insert_refines
#print axioms list_add_refines
#print axioms list_neg_refines
#print axioms list_mul_refines
end GIR.Algebra.OwnershipQuotient
