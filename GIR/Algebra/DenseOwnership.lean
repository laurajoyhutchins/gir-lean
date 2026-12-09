import GIR.Algebra.OwnershipIndex

namespace GIR.Algebra

abbrev ownerSlots (c a : Nat) := (c+1)*(c+2)^a
abbrev DenseOwner (c a : Nat) := Vector Int (ownerSlots c a)

def denseZero (c a : Nat) : DenseOwner c a := Vector.replicate _ 0

def denseInsert (c a : Nat) (e : Exponent) (z : Int) (p : DenseOwner c a) : DenseOwner c a :=
  match h : ownerKey c a e with
  | none => p
  | some k =>
    let i := ownerIndex c k
    have hi : i < ownerSlots c a := ownerIndex_lt c a k (ownerKey_mem c a e k h)
    p.set i (z + p[i]) hi

def denseAdd {c a : Nat} (p q : DenseOwner c a) : DenseOwner c a := p.zipWith Int.add q
def denseNeg {c a : Nat} (p : DenseOwner c a) : DenseOwner c a := p.map Int.neg

/-- Specification view; not used by executable arithmetic. -/
def denseTerms (c a : Nat) (p : DenseOwner c a) : Poly :=
  (List.finRange (ownerSlots c a)).map fun i => (ownerDecode c a i.val, p[i.val])

def denseMul (c a : Nat) (p q : DenseOwner c a) : DenseOwner c a :=
  (List.finRange (ownerSlots c a)).foldl (fun acc i =>
    (List.finRange (ownerSlots c a)).foldl (fun b j =>
      denseInsert c a (List.zipWith (·+·) (ownerDecode c a i.val) (ownerDecode c a j.val))
        (p[i.val]*q[j.val]) b) acc) (denseZero c a)

def denseAlgebra (c a : Nat) : MarkedAlgebra (DenseOwner c a) :=
  ⟨denseZero c a, fun w z => denseInsert c a (List.replicate w 0) z (denseZero c a),
    denseInsert c a, denseAdd, denseNeg, denseMul c a⟩

private theorem sum_add (xs : List X) (f g : X → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_zero (xs : List X) : (xs.map fun _ => (0 : Int)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem sum_single [DecidableEq X] (xs : List X) (i : X) (z : Int)
    (h : xs.Nodup) : (xs.map fun j => if i = j then z else 0).sum =
      if i ∈ xs then z else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := List.nodup_cons.mp h
    simp only [List.map_cons,List.sum_cons,ih hh.2,List.mem_cons]
    by_cases he : i = x
    · subst x; simp [hh.1]
    · by_cases hm : i ∈ xs <;> simp [he,hm]

private theorem sum_neg (xs : List X) (f : X → Int) :
    (xs.map fun x => -f x).sum = -(xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

def denseObserve (c a : Nat) (w : Exponent → Int) (p : DenseOwner c a) : Int :=
  observe w (denseTerms c a p)

private theorem observe_as_sum (c a : Nat) (w : Exponent → Int) (p : DenseOwner c a) :
    denseObserve c a w p = ((List.finRange (ownerSlots c a)).map fun i =>
      p[i.val] * w (ownerDecode c a i.val)).sum := by
  simp [denseObserve,denseTerms,observe,List.map_map,Function.comp_def]

theorem denseZero_observe (c a : Nat) (w : Exponent → Int) :
    denseObserve c a w (denseZero c a) = 0 := by
  rw [observe_as_sum]
  simp only [denseZero,Vector.getElem_replicate,Int.zero_mul]
  exact sum_zero _

theorem denseAdd_observe (c a : Nat) (w : Exponent → Int) (p q : DenseOwner c a) :
    denseObserve c a w (denseAdd p q) = denseObserve c a w p + denseObserve c a w q := by
  simp only [observe_as_sum,denseAdd,Vector.getElem_zipWith]
  change ((List.finRange (ownerSlots c a)).map fun i => (p[i.val]+q[i.val])*w (ownerDecode c a i.val)).sum = _
  simp only [Int.add_mul]
  exact sum_add _ _ _

theorem denseNeg_observe (c a : Nat) (w : Exponent → Int) (p : DenseOwner c a) :
    denseObserve c a w (denseNeg p) = -denseObserve c a w p := by
  simp only [observe_as_sum,denseNeg,Vector.getElem_map]
  change ((List.finRange (ownerSlots c a)).map fun i => (-p[i.val])*w (ownerDecode c a i.val)).sum = _
  simp only [Int.neg_mul]
  exact sum_neg _ _

private theorem denseSet_observe (c a : Nat) (w : Exponent → Int) (p : DenseOwner c a)
    (i : Fin (ownerSlots c a)) (z : Int) :
    denseObserve c a w (p.set i.val (z+p[i.val]) i.isLt) =
      z*w (ownerDecode c a i.val) + denseObserve c a w p := by
  simp only [observe_as_sum,Vector.getElem_set]
  let xs := List.finRange (ownerSlots c a)
  let f := fun j : Fin (ownerSlots c a) => if i = j then z*w (ownerDecode c a i.val) else 0
  let g := fun j : Fin (ownerSlots c a) => p[j.val]*w (ownerDecode c a j.val)
  have he : (xs.map fun j => (if i.val = j.val then z+p[i.val] else p[j.val])*w (ownerDecode c a j.val)) =
      xs.map (fun j => f j + g j) := by
    apply List.map_congr_left
    intro j _
    by_cases h : i = j
    · subst j; simp [f,g,Int.add_mul]
    · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
      simp [f,g,h,hv]
  change (xs.map _).sum = _ + (xs.map g).sum
  rw [he,sum_add]
  have hs := sum_single xs i (z*w (ownerDecode c a i.val)) (List.nodup_finRange _)
  simp only [xs,List.mem_finRange,ite_true] at hs
  change (xs.map f).sum = _ at hs
  rw [hs]

theorem denseInsert_observe (c a : Nat) (w : Exponent → Int) (e : Exponent) (z : Int)
    (p : DenseOwner c a) : denseObserve c a w (denseInsert c a e z p) =
      z*liftWeight c a w e + denseObserve c a w p := by
  unfold denseInsert
  split
  · rename_i h; simp [liftWeight,h]
  · rename_i k h
    have hk := ownerKey_mem c a e k h
    have hi : ownerIndex c k < ownerSlots c a := ownerIndex_lt c a k hk
    have he := denseSet_observe c a w p ⟨ownerIndex c k,hi⟩ z
    have hw : liftWeight c a w e = w k := by simp [liftWeight,h]
    rw [hw]
    change denseObserve c a w (p.set (ownerIndex c k) (z+p[ownerIndex c k]) hi) = _
    change denseObserve c a w (p.set (ownerIndex c k) (z+p[ownerIndex c k]) hi) = _ at he
    rw [ownerDecode_index c a k hk] at he
    exact he

private theorem denseRow_observe (c a : Nat) (w : Exponent → Int) (e : Exponent) (v : Int)
    (q acc : DenseOwner c a) (js : List (Fin (ownerSlots c a))) :
    denseObserve c a w (js.foldl (fun b j =>
      denseInsert c a (List.zipWith (·+·) e (ownerDecode c a j.val)) (v*q[j.val]) b) acc) =
      denseObserve c a w acc + v * (js.map fun j => q[j.val] * liftWeight c a w
        (List.zipWith (·+·) e (ownerDecode c a j.val))).sum := by
  induction js generalizing acc with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons,ih,denseInsert_observe,List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc]
    omega

private theorem denseFold_observe (c a : Nat) (w : Exponent → Int) (p q acc : DenseOwner c a)
    (is : List (Fin (ownerSlots c a))) :
    denseObserve c a w (is.foldl (fun b i => (List.finRange (ownerSlots c a)).foldl (fun d j =>
      denseInsert c a (List.zipWith (·+·) (ownerDecode c a i.val) (ownerDecode c a j.val))
        (p[i.val]*q[j.val]) d) b) acc) =
    denseObserve c a w acc + (is.map fun i => p[i.val] * denseObserve c a
      (fun f => liftWeight c a w (List.zipWith (·+·) (ownerDecode c a i.val) f)) q).sum := by
  induction is generalizing acc with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    rw [denseRow_observe c a w (ownerDecode c a i.val) p[i.val] q acc]
    rw [observe_as_sum c a _ q]
    omega

theorem denseMul_observe (c a : Nat) (w : Exponent → Int) (p q : DenseOwner c a) :
    denseObserve c a w (denseMul c a p q) =
      observe (liftWeight c a w) (mul (denseTerms c a p) (denseTerms c a q)) := by
  rw [denseMul,denseFold_observe,denseZero_observe,Int.zero_add,observe_mul]
  change _ = denseObserve c a (fun e => denseObserve c a
    (fun f => liftWeight c a w (List.zipWith (·+·) e f)) q) p
  rw [observe_as_sum]

private theorem ownerKey_of_mem (c a : Nat) (k : Exponent) (h : k ∈ ownerKeys c a) :
    ownerKey c a k = some k := by
  induction a generalizing k with
  | zero =>
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    have hd' := List.mem_range.mp hd
    simp [ownerKey,show d ≤ c by omega]
  | succ a ih =>
    obtain ⟨d,hd,hk⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
    have hd' := List.mem_range.mp hd
    simp [ownerKey,ih t ht,Nat.min_eq_right (show d ≤ c+1 by omega)]

theorem denseObserve_lift (c a : Nat) (w : Exponent → Int) (p : DenseOwner c a) :
    denseObserve c a (liftWeight c a w) p = denseObserve c a w p := by
  simp only [observe_as_sum]
  congr 1
  apply List.map_congr_left
  intro i _
  have hk := ownerKey_of_mem c a _ (ownerDecode_mem c a i.val i.isLt)
  simp [liftWeight,hk]

def DenseOwnerEq (c a : Nat) (p : Poly) (q : DenseOwner c a) : Prop :=
  ∀ w, observe (liftWeight c a w) p = denseObserve c a w q

private theorem denseOwnerEq_ownerEq {c a : Nat} {p : Poly} {q : DenseOwner c a}
    (h : DenseOwnerEq c a p q) : OwnerEq c a p (denseTerms c a q) := by
  intro w
  change _ = denseObserve c a (liftWeight c a w) q
  rw [denseObserve_lift]
  exact h w

theorem sparse_dense_interpretation (c a : Nat) :
    Interpretation sparseAlgebra (denseAlgebra c a) (DenseOwnerEq c a) := by
  constructor
  · intro w; change 0 = denseObserve c a w (denseZero c a); rw [denseZero_observe]
  · intro u z w
    change observe (liftWeight c a w) (scalar u z) =
      denseObserve c a w (denseInsert c a (List.replicate u 0) z (denseZero c a))
    rw [observe_scalar,denseInsert_observe,denseZero_observe,Int.add_zero]
  · intro e z p q hp w
    change observe (liftWeight c a w) (insertTerm e z p) = denseObserve c a w (denseInsert c a e z q)
    rw [observe_insert,denseInsert_observe,hp w]
  · intro p q r s hp hr w
    change observe (liftWeight c a w) (add p r) = denseObserve c a w (denseAdd q s)
    rw [observe_add,denseAdd_observe,hp w,hr w]
  · intro p q hp w
    change observe (liftWeight c a w) (neg p) = denseObserve c a w (denseNeg q)
    rw [observe_neg,denseNeg_observe,hp w]
  · intro p q r s hp hr w
    change observe (liftWeight c a w) (mul p r) = denseObserve c a w (denseMul c a q s)
    rw [denseMul_observe]
    exact ownerEq_mul (denseOwnerEq_ownerEq hp) (denseOwnerEq_ownerEq hr) w

#print axioms denseInsert_observe
#print axioms denseMul_observe
#print axioms sparse_dense_interpretation
end GIR.Algebra
