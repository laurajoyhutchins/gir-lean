import GIR.Complexity.Polynomial.PolyTDenseProduct
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedConvolution

/-! Numbered counterpart of the original compiler certificate, with unchanged operations and proof bounds. -/
namespace GIR.Complexity.PolyTDenseProduct
open Groundwork PolyTContractionTable PolyTDenseConvolution
open GIR.Algebra.DensePairUpdate
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem fold_charge {α : Type} (f : TableData → α → TableData) (charge : α → Nat)
    (xs : List α) (z : TableData) (h : ∀ a v, mass (f a v) ≤ mass a + charge v) :
    mass (xs.foldl f z) ≤ mass z + (xs.map charge).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons v vs ih =>
    have ht := ih (f z v)
    have hv := h z v
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem range_mass (xs : TableData) :
    (((List.range xs.length).map (fun i => (xs.getD i 0).natAbs)).sum) = mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,List.getD_cons_zero,List.getD_cons_succ,List.map_cons,List.sum_cons]
    rw [ih,mass_cons]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem row_mass (p : Context) (i : Nat) (acc : TableData) :
    mass (row p i acc) ≤ mass acc + (p.2.2.1.getD i 0).natAbs*mass p.2.2.2 := by
  unfold row
  have h := fold_charge (fun a j => pairUpdate p i j a)
    (fun j => (p.2.2.1.getD i 0).natAbs*(p.2.2.2.getD j 0).natAbs)
    (List.range p.2.2.2.length).reverse acc (fun a j => pair_mass _ _ _ _)
  rw [List.map_reverse,List.sum_reverse,List.sum_map_mul_left,range_mass] at h
  exact h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem mass_zeros (xs : TableData) : mass (xs.map fun _ => (0:Int)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,mass_cons,Int.natAbs_zero,ih,Nat.zero_add]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem fold_length {α : Type} (f : TableData → α → TableData) (xs : List α) (z : TableData)
    (h : ∀ a v, (f a v).length = a.length) : (xs.foldl f z).length = z.length := by
  induction xs generalizing z with
  | nil => rfl
  | cons v vs ih => rw [List.foldl_cons,ih,h]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem pair_length (o : Option Nat) (x y : Int) (xs : TableData) :
    (applyPair o x y xs).length = xs.length := by
  cases o <;> simp [applyPair]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem mass_le_pow_len (xs : TableData) : mass xs ≤ 2^(len xs) := by
  induction xs with
  | nil => simp [len_nil]
  | cons x xs ih =>
    have hx : x.natAbs ≤ 2^(len x) := by
      exact (Nat.le_of_lt (Nat.lt_size_self _)).trans (Nat.pow_le_pow_right (by decide) (by rw [len_int]; omega))
    have h₁ := hx.trans (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show len x ≤ len x+len xs by omega))
    have h₂ := ih.trans (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show len xs ≤ len x+len xs by omega))
    rw [len_cons, Nat.pow_add, mass_cons]
    change x.natAbs + mass xs ≤ 2^(len x+len xs)*4
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem product_length (c : Nat) (ws : List Nat) (xs : List TableData) (z : TableData) :
    (xs.foldl (fun a y => convolution (c,ws,a,y)) z).length = z.length :=
  fold_length _ _ _ (fun a y => convolution_length (c,ws,a,y))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem product_mass_pow (c : Nat) (ws : List Nat) (xs : List TableData) (z : TableData)
    (b q : Nat) (hz : mass z ≤ 2^b) (hx : ∀ y ∈ xs, mass y ≤ 2^q) :
    mass (xs.foldl (fun a y => convolution (c,ws,a,y)) z) ≤ 2^(b+xs.length*q) := by
  induction xs generalizing z b with
  | nil => simpa using hz
  | cons y ys ih =>
    have hy := hx y (by simp)
    have h := convolution_mass (c,ws,z,y)
    have hm : mass (convolution (c,ws,z,y)) ≤ 2^(b+q) := by
      rw [Nat.pow_add]
      exact h.trans (Nat.mul_le_mul hz hy)
    have ht := ih (convolution (c,ws,z,y)) (b+q) hm (fun t ht => hx t (by simp [ht]))
    simp only [List.foldl_cons,List.length_cons,Nat.succ_mul]
    convert ht using 1 <;> congr 1 <;> omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def product_numbered : NumberedPolyTWitness product := by
  unfold product
  refine NumberedPolyTWitness.foldlBound (l := fun p : ProductInput => p.2.2.2)
    (a := fun p : ProductInput => p.2.2.1)
    (g:=fun (p : ProductInput) (a y : TableData) => convolution (p.1,p.2.1,a,y))
    NumberedPolyTWitness.id'.snd.snd.snd NumberedPolyTWitness.id'.snd.snd.fst ?_ ?_
  · exact NumberedPolyTWitness.comp convolution_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.fst
      (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.snd.fst (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd.fst NumberedPolyTWitness.id'.snd.snd)))
  · let B := fun n : Nat => (n+1)*n
    let hB : PBWitness B := (PBWitness.id'.add (PBWitness.const 1)).mul PBWitness.id'
    refine ⟨fun n => n*(3*(B n+1)+7)+2,
      (PBWitness.id'.mul (((PBWitness.const 3).mul (hB.add (PBWitness.const 1))).add (PBWitness.const 7))).add (PBWitness.const 2),?_⟩
    intro p k
    rcases p with ⟨c,ws,z,xs⟩
    let n := len (c,ws,z,xs)
    have hnz : len z ≤ n := by dsimp [n]; simp only [len_pair]; omega
    have hnx : len xs ≤ n := by dsimp [n]; simp only [len_pair]; omega
    have hz := (mass_le_pow_len z).trans (Nat.pow_le_pow_right (by decide) hnz)
    have hx : ∀ y ∈ xs.take k, mass y ≤ 2^n := by
      intro y hy
      exact (mass_le_pow_len y).trans (Nat.pow_le_pow_right (by decide) ((len_le_of_mem (List.mem_of_mem_take hy)).trans hnx))
    have hm := product_mass_pow c ws (xs.take k) z n n hz hx
    have hN : (xs.take k).length ≤ n := (List.length_take_le' _ _).trans ((length_le_len _).trans hnx)
    have he : n+(xs.take k).length*n ≤ B n := by
      unfold B
      rw [Nat.add_mul,Nat.one_mul]
      have h := Nat.mul_le_mul_right n hN
      omega
    have h := len_of_mass _ (B n) (hm.trans (Nat.pow_le_pow_right (by decide) he))
    rw [product_length] at h
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ((length_le_len z).trans hnz)) _)

end GIR.Complexity.PolyTDenseProduct
