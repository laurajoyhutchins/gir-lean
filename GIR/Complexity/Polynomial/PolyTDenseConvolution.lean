import GIR.Complexity.Polynomial.PolyTDensePair
import GIR.Algebra.ListCoefficients
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Composition.NumberedDensePair

/-! Compile the descending list convolution using the shared typed fold
library. The row and outer index ranges are bounded by the input lists.
The direct coefficient observation is independent of the compiler encoding. -/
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
      simp only [List.getD_eq_getElem?_getD] at h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, len_cons]
      omega

theorem signedMul_len (x y : Int) : len (x*y) ≤ len x + len y := by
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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def pairUpdate_numbered :
    PolyTWitness (fun p : RowInput × List Int × Nat =>
      pairUpdate p.1.1 p.1.2.1 p.2.2 p.2.1) := by
  let ht := PolyTWitness.comp
    (g := fun p : RowInput × List Int × Nat =>
      (p.1.1.1,p.1.2.1,p.2.2,p.1.1.2.1)) targetFold_numbered (by numbered_fun)
  let hx : PolyTWitness (fun p : RowInput × List Int × Nat =>
      p.1.1.2.2.1.getD p.1.2.1 0) := by numbered_fun
  let hy : PolyTWitness (fun p : RowInput × List Int × Nat =>
      p.1.1.2.2.2.getD p.2.2 0) := by numbered_fun
  let ha : PolyTWitness (fun p : RowInput × List Int × Nat => p.2.1) := by numbered_fun
  exact PolyTWitness.comp update_numbered (PolyTWitness.prodMk ht (PolyTWitness.prodMk hx (PolyTWitness.prodMk hy ha)))

theorem pairUpdate_poly :
    PolyT (fun p : RowInput × List Int × Nat =>
      pairUpdate p.1.1 p.1.2.1 p.2.2 p.2.1) := pairUpdate_numbered.toPolyT

theorem pairUpdate_len (p : Context) (i j : Nat) (acc : List Int) :
    len (pairUpdate p i j acc) ≤ len acc + (len p + 2*len (0 : Int)) := by
  have h := applyPair_len (target p i j) (p.2.2.1.getD i 0) (p.2.2.2.getD j 0) acc
  have hl := getD_len p.2.2.1 i
  have hr := getD_len p.2.2.2 j
  rcases p with ⟨c,ws,l,r⟩
  simp only [len_pair] at *
  unfold pairUpdate
  simp only [] at *
  omega

def row (p : Context) (i : Nat) (acc : List Int) : List Int :=
  ((List.range p.2.2.2.length).reverse).foldl (fun a j => pairUpdate p i j a) acc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def row_numbered :
    PolyTWitness (fun p : RowInput => row p.1 p.2.1 p.2.2) := by
  let hr : PolyTWitness (fun p : RowInput => p.1.2.2.2) := by numbered_fun
  let hl := PolyTWitness.reverse (PolyTWitness.range (PolyTWitness.unary_of_length hr))
  unfold row
  refine PolyTWitness.foldlAddBound
    (g := fun (p : RowInput) a j => pairUpdate p.1 p.2.1 j a)
    hl (by numbered_fun) pairUpdate_numbered
    ⟨fun n => n+2*len (0 : Int), PBWitness.id'.add (PBWitness.const _), ?_⟩
  intro p a j hj
  have h := pairUpdate_len p.1 p.2.1 j a
  rcases p with ⟨p,i,acc⟩
  simp only [len_pair] at *
  exact h.trans (by omega)

theorem row_poly :
    PolyT (fun p : RowInput => row p.1 p.2.1 p.2.2) := row_numbered.toPolyT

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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def convolution_numbered : PolyTWitness convolution := by
  let hl : PolyTWitness (fun p : Context => p.2.2.1) := by numbered_fun
  let hi := PolyTWitness.reverse (PolyTWitness.range (PolyTWitness.unary_of_length hl))
  unfold convolution
  refine PolyTWitness.foldlAddBound (g := fun (p : Context) a i => row p i a)
    hi (by numbered_fun) ?_
    ⟨fun n => n*(n+2*len (0 : Int)), PBWitness.id'.mul (PBWitness.id'.add (PBWitness.const _)), ?_⟩
  · exact PolyTWitness.comp
      (g := fun p : Context × List Int × Nat => (p.1,p.2.2,p.2.1))
      row_numbered (by numbered_fun)
  · intro p a i hi
    exact row_len p i a

theorem convolution_poly : PolyT convolution := convolution_numbered.toPolyT

/-- The actual radix-based convolution has the direct list coefficient semantics. -/
theorem convolution_value (c a : Nat) (left right : List Int) :
    convolution (c,radixWeights c a,left,right) = listConvolve c a left right := by
  simp [convolution,row,listConvolve,listRow,pairUpdate,target_value]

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
#print axioms convolution_value
#print axioms scatter_poly
end GIR.Complexity.PolyTDenseConvolution
