import GIR.Complexity.Polynomial.PolyTDensePair
import GIR.Algebra.CoefficientScatter

/-! Compile the existing descending convolution using the shared typed
fold library. Lists here are compiler encoding views of the dense arrays.
The row and outer index ranges have lengths bounded by the input lists.
No alternate polynomial algebra, physical layout or supplied target. -/
namespace GIR.Complexity.PolyTDenseConvolution
open Groundwork GIR.Algebra.OwnershipQuotient
open GIR.Algebra.DensePairUpdate PolyTDensePair

/-- The exact source observation of a coefficient lookup, including the
default zero outside the list. -/
private theorem getD_len (xs : List Int) (i : Nat) :
    len (xs.getD i 0) ≤ len xs + len (0 : Int) := by
  induction xs generalizing i with
  | nil => simp [len_nil]
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some, len_cons]; omega
    | succ i =>
      have h := ih i
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, len_cons]
      omega

private theorem signedMul_len (x y : Int) : len (x*y) ≤ len x + len y := by
  have h := PolyT.len_mul_le x.natAbs y.natAbs
  rw [len_nat, len_nat, len_nat] at h
  rw [len_int, len_int, len_int, Int.natAbs_mul]
  omega

/-- A pair changes at most one encoded coefficient. Its growth is
additive in the product's encoded length even for arbitrary accumulators. -/
theorem applyPair_len (target : Option Nat) (x y : Int) (xs : List Int) :
    len (applyPair target x y xs) ≤ len xs + len x + len y := by
  cases target with
  | none => simp [applyPair]; omega
  | some k =>
    induction xs generalizing k with
    | nil => simp [applyPair]; omega
    | cons z zs ih =>
      cases k with
      | zero =>
        have hs := GIR.AnthropicProbe.signedAdd_len z (x*y)
        have hm := signedMul_len x y
        simp [applyPair, len_cons]
        omega
      | succ k =>
        have h := ih k
        simp only [applyPair] at h
        simp [applyPair, len_cons]
        omega

/-- Parameters shared by every pair in one convolution: cap, computed
radix weights, and the two input table views. -/
abbrev Context := Nat × List Nat × List Int × List Int
abbrev RowInput := Context × Nat × List Int

def target (p : Context) (i j : Nat) : Option Nat :=
  digitFinish p.1 (p.2.1.foldl (digitStep p.1) ((i,j),0))

theorem target_value (c a i j : Nat) (left right : List Int) :
    target (c,radixWeights c a,left,right) i j = cellProduct c a i j := by
  unfold target
  rw [digitFold_value]
  cases cellProduct c a i j <;> simp

def pairUpdate (p : Context) (i j : Nat) (acc : List Int) : List Int :=
  applyPair (target p i j) (p.2.2.1.getD i 0) (p.2.2.2.getD j 0) acc

theorem pairUpdate_poly :
    PolyT (fun p : RowInput × List Int × Nat =>
      pairUpdate p.1.1 p.1.2.1 p.2.2 p.2.1) := by
  have ht := PolyT.comp
    (g := fun p : RowInput × List Int × Nat =>
      (p.1.1.1,p.1.2.1,p.2.2,p.1.1.2.1)) targetFold_poly (by fun_prop)
  have hx : PolyT (fun p : RowInput × List Int × Nat =>
      p.1.1.2.2.1.getD p.1.2.1 0) := by fun_prop
  have hy : PolyT (fun p : RowInput × List Int × Nat =>
      p.1.1.2.2.2.getD p.2.2 0) := by fun_prop
  have ha : PolyT (fun p : RowInput × List Int × Nat => p.2.1) := by fun_prop
  exact PolyT.comp update_poly (PolyT.prodMk ht (PolyT.prodMk hx (PolyT.prodMk hy ha)))

theorem pairUpdate_len (p : Context) (i j : Nat) (acc : List Int) :
    len (pairUpdate p i j acc) ≤ len acc + (len p + 2*len (0 : Int)) := by
  have h := applyPair_len (target p i j) (p.2.2.1.getD i 0) (p.2.2.2.getD j 0) acc
  have hl := getD_len p.2.2.1 i
  have hr := getD_len p.2.2.2 j
  rcases p with ⟨c,ws,l,r⟩
  simp only [len_pair] at *
  unfold pairUpdate
  simp only [Prod.fst,Prod.snd] at *
  omega

def row (p : Context) (i : Nat) (acc : List Int) : List Int :=
  ((List.range p.2.2.2.length).reverse).foldl (fun a j => pairUpdate p i j a) acc

theorem row_poly :
    PolyT (fun p : RowInput => row p.1 p.2.1 p.2.2) := by
  have hr : PolyT (fun p : RowInput => p.1.2.2.2) := by fun_prop
  have hl := PolyT.reverse (PolyT.range (Unary.of_length hr))
  unfold row
  refine PolyT.foldl_add
    (g := fun (p : RowInput) a j => pairUpdate p.1 p.2.1 j a)
    hl (by fun_prop) pairUpdate_poly
    ⟨fun n => n+2*len (0 : Int), PB.id'.add (PB.const _), ?_⟩
  intro p a j hj
  have h := pairUpdate_len p.1 p.2.1 j a
  rcases p with ⟨p,i,acc⟩
  simp only [len_pair] at *
  exact h.trans (by omega)

private theorem row_fold_len (p : Context) (i : Nat) (js : List Nat) (acc : List Int) :
    len (js.foldl (fun a j => pairUpdate p i j a) acc) ≤
      len acc + js.length*(len p+2*len (0 : Int)) := by
  induction js generalizing acc with
  | nil => simp
  | cons j js ih =>
    have h := ih (pairUpdate p i j acc)
    have hs := pairUpdate_len p i j acc
    rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
    exact h.trans (by omega)

theorem row_len (p : Context) (i : Nat) (acc : List Int) :
    len (row p i acc) ≤ len acc + len p*(len p+2*len (0 : Int)) := by
  have h := row_fold_len p i ((List.range p.2.2.2.length).reverse) acc
  have hr := length_le_len p.2.2.2
  have hp : len p.2.2.2 ≤ len p := by
    rcases p with ⟨c,ws,l,r⟩
    simp only [len_pair]
    omega
  simp only [List.length_reverse, List.length_range] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hr.trans hp)) _)

def convolution (p : Context) : List Int :=
  ((List.range p.2.2.1.length).reverse).foldl (fun a i => row p i a)
    (p.2.2.1.map (fun _ => (0 : Int)))

theorem convolution_poly : PolyT convolution := by
  have hl : PolyT (fun p : Context => p.2.2.1) := by fun_prop
  have hi := PolyT.reverse (PolyT.range (Unary.of_length hl))
  unfold convolution
  refine PolyT.foldl_add (g := fun (p : Context) a i => row p i a)
    hi (by fun_prop) ?_
    ⟨fun n => n*(n+2*len (0 : Int)), PB.id'.mul (PB.id'.add (PB.const _)), ?_⟩
  · exact PolyT.comp
      (g := fun p : Context × List Int × Nat => (p.1,p.2.2,p.2.1))
      row_poly (by fun_prop)
  · intro p a i hi
    exact row_len p i a

/-- This is the #246 pair observation, used rather than re-proving
scatterStep against a second array implementation. -/
theorem pairUpdate_array (c a i j : Nat) (left right acc : Array Int) :
    pairUpdate (c,radixWeights c a,left.toList,right.toList) i j acc.toList =
      (pairScatter c a right i (arrayRead left i) j acc).toList := by
  rw [pairScatter_toList]
  simp [pairUpdate, target_value, arrayRead, List.getD_eq_getElem?_getD]

/-- Descending row transport, preserving the exact original visit order.
No commutativity or cancellation assumption is needed. -/
theorem row_array_prefix (c a i n : Nat) (left right acc : Array Int) :
    ((List.range n).reverse).foldl
      (fun z j => pairUpdate (c,radixWeights c a,left.toList,right.toList) i j z)
      acc.toList =
      (scatterRow c a right i (arrayRead left i) n acc).toList := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.foldl_cons, scatterRow]
    rw [pairUpdate_array]
    exact ih _

theorem row_array (c a i : Nat) (left right acc : Array Int)
    (hr : right.size = cells c a) :
    row (c,radixWeights c a,left.toList,right.toList) i acc.toList =
      (scatterRow c a right i (arrayRead left i) (cells c a) acc).toList := by
  simpa [row, hr] using row_array_prefix c a i (cells c a) left right acc

theorem rows_array_prefix (c a n : Nat) (left right acc : Array Int)
    (hr : right.size = cells c a) :
    ((List.range n).reverse).foldl
      (fun z i => row (c,radixWeights c a,left.toList,right.toList) i z) acc.toList =
      (scatterRows c a left right n acc).toList := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.foldl_cons, scatterRows]
    rw [row_array _ _ _ _ _ _ hr]
    exact ih _

/-- Exact dense convolution, on the same admitted table shapes as the
existing scatter correctness and mass bounds. -/
theorem convolution_array (c a : Nat) (left right : Array Int)
    (hl : left.size = cells c a) (hr : right.size = cells c a) :
    convolution (c,radixWeights c a,left.toList,right.toList) =
      (scatter c a left right).toList := by
  have hz : left.toList.map (fun _ => (0 : Int)) =
      (Array.replicate (cells c a) (0 : Int)).toList := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp
  unfold convolution scatter
  simp only [Prod.snd, Array.length_toList, hl, hz]
  exact rows_array_prefix c a (cells c a) left right _ hr

/-- The uniform local compiler certificate, including computation of the
radix weights. No precomputed target list is admitted. -/
theorem scatter_poly {α : Type} [Enc α] {c a : α → Nat}
    {l r : α → List Int} (hc : PolyT c) (ha : Unary a)
    (hl : PolyT l) (hr : PolyT r) :
    PolyT (fun x => convolution (c x,radixWeights (c x) (a x),l x,r x)) :=
  PolyT.comp convolution_poly
    (PolyT.prodMk hc (PolyT.prodMk (radixWeights_poly hc ha) (PolyT.prodMk hl hr)))

example : convolution (1,radixWeights 1 0,[2,3],[4,-2]) = [8,8] := by decide
example : convolution (1,radixWeights 1 0,[0,3],[0,-2]) = [0,0] := by decide

#print axioms applyPair_len
#print axioms pairUpdate_poly
#print axioms row_poly
#print axioms row_len
#print axioms convolution_poly
#print axioms convolution_array
#print axioms scatter_poly
end GIR.Complexity.PolyTDenseConvolution
