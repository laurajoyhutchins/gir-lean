import GIR.Complexity.Polynomial.PolyTContractionTable
import GIR.Foundations.ResourceFold
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Polynomial.PolyTDenseConvolution

/-! Polynomial compilation of the product used in the concrete assignment
transition. Bounds apply even to arbitrary encoded coefficient lists and
radix weights: the multiplication need not be a valid quotient table to
satisfy the mass and length bounds. -/
namespace GIR.Complexity.PolyTDenseProduct
open Groundwork PolyTContractionTable PolyTDenseConvolution
open GIR.Algebra.DensePairUpdate
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def mass (xs : TableData) : Nat := (xs.map Int.natAbs).sum
@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem mass_cons (z : Int) (zs : TableData) : mass (z::zs) = z.natAbs+mass zs := rfl

theorem pair_mass (o : Option Nat) (x y : Int) (xs : TableData) :
    mass (applyPair o x y xs) ≤ mass xs + x.natAbs*y.natAbs := by
  cases o with
  | none => simp [applyPair]
  | some k =>
    induction xs generalizing k with
    | nil => simp [applyPair]
    | cons z zs ih =>
      cases k with
      | zero =>
        have h := Int.natAbs_add_le z (x*y)
        rw [Int.natAbs_mul] at h
        change mass ((z+x*y)::zs) ≤ mass (z::zs)+x.natAbs*y.natAbs
        simp only [mass_cons]
        omega
      | succ k =>
        have h := ih k
        change mass (z::applyPair (some k) x y zs) ≤ mass (z::zs)+x.natAbs*y.natAbs
        simp only [mass_cons]
        omega

private theorem range_mass (xs : TableData) :
    (((List.range xs.length).map (fun i => (xs.getD i 0).natAbs)).sum) = mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,List.getD_cons_zero,List.getD_cons_succ]
    rw [ih,mass_cons]

private theorem row_mass (p : Context) (i : Nat) (acc : TableData) :
    mass (row p i acc) ≤ mass acc + (p.2.2.1.getD i 0).natAbs*mass p.2.2.2 := by
  unfold row
  have h := GIR.ResourceAlgebra.weighted_growth (List.range p.2.2.2.length).reverse
    (fun a j => pairUpdate p i j a)
    (fun j => (p.2.2.1.getD i 0).natAbs*(p.2.2.2.getD j 0).natAbs)
    mass acc (fun j _ a => pair_mass _ _ _ _)
  rw [List.map_reverse,List.sum_reverse,List.sum_map_mul_left,range_mass] at h
  exact h

private theorem mass_zeros (xs : TableData) : mass (xs.map fun _ => (0:Int)) = 0 := by
  simp [mass,List.map_const']

/-- Exact unsigned mass budget for the actual list convolution, including
malformed lists and arbitrary supplied radix weights. -/
theorem convolution_mass (p : Context) : mass (convolution p) ≤ mass p.2.2.1*mass p.2.2.2 := by
  unfold convolution
  have h := GIR.ResourceAlgebra.weighted_growth (List.range p.2.2.1.length).reverse
    (fun a i => row p i a) (fun i => (p.2.2.1.getD i 0).natAbs*mass p.2.2.2)
    mass (p.2.2.1.map fun _ => (0:Int)) (fun i _ a => row_mass p i a)
  rw [List.map_reverse,List.sum_reverse,List.sum_map_mul_right,range_mass,mass_zeros,Nat.zero_add] at h
  exact h

private theorem fold_length {α : Type} (f : TableData → α → TableData) (xs : List α) (z : TableData)
    (h : ∀ a v, (f a v).length = a.length) : (xs.foldl f z).length = z.length :=
  GIR.foldl_preserves (fun a => a.length = z.length) f xs z rfl
    (fun a v _ ha => (h a v).trans ha)

private theorem pair_length (o : Option Nat) (x y : Int) (xs : TableData) :
    (applyPair o x y xs).length = xs.length := by
  cases o <;> simp [applyPair]

theorem convolution_length (p : Context) : (convolution p).length = p.2.2.1.length := by
  unfold convolution
  rw [fold_length]
  · simp
  · intro a i
    unfold row
    exact fold_length _ _ _ (fun b j => pair_length _ _ _ _)

theorem mass_le_pow_len (xs : TableData) : mass xs ≤ 2^(len xs) := by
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

/-- Storage bound in terms of the unsigned mass exponent, without
materializing the mass or the power in the executable. -/
theorem len_of_mass (xs : TableData) (b : Nat) (h : mass xs ≤ 2^b) :
    len xs ≤ xs.length*(3*(b+1)+7)+2 := by
  induction xs with
  | nil => simp [len_nil]
  | cons x xs ih =>
    change x.natAbs + mass xs ≤ 2^b at h
    have hx : Nat.size x.natAbs ≤ b+1 := by
      apply Nat.size_le.mpr
      rw [Nat.pow_succ]
      have hp : 0 < (2:Nat)^b := Nat.pow_pos (by decide)
      omega
    have ht := ih (by omega)
    rw [len_cons,len_int,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

abbrev ProductInput := Nat × List Nat × TableData × List TableData

def product (p : ProductInput) : TableData :=
  p.2.2.2.foldl (fun acc y => convolution (p.1,p.2.1,acc,y)) p.2.2.1

private theorem product_length (c : Nat) (ws : List Nat) (xs : List TableData) (z : TableData) :
    (xs.foldl (fun a y => convolution (c,ws,a,y)) z).length = z.length :=
  fold_length _ _ _ (fun a y => convolution_length (c,ws,a,y))

private theorem product_mass_pow (c : Nat) (ws : List Nat) (xs : List TableData) (z : TableData)
    (b q : Nat) (hz : mass z ≤ 2^b) (hx : ∀ y ∈ xs, mass y ≤ 2^q) :
    mass (xs.foldl (fun a y => convolution (c,ws,a,y)) z) ≤ 2^(b+xs.length*q) := by
  exact GIR.ResourceAlgebra.foldl_uniform_charge xs
    (fun a y => convolution (c,ws,a,y)) (fun a k => mass a ≤ 2^k) z b q hz
    (fun y hy a k ha => by
      rw [Nat.pow_add]
      exact (convolution_mass _).trans (Nat.mul_le_mul ha (hx y hy)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
/-- The actual pure assignment update uses a fold of polynomial-time
convolutions. The encoded lengths of all prefixes are polynomial, even
when the number of factors is part of the input. -/
def product_numbered : PolyTWitness product := by
  unfold product
  refine PolyTWitness.foldlBound (l := fun p : ProductInput => p.2.2.2)
    (a := fun p : ProductInput => p.2.2.1)
    (g:=fun (p : ProductInput) (a y : TableData) => convolution (p.1,p.2.1,a,y))
    PolyTWitness.id'.snd.snd.snd PolyTWitness.id'.snd.snd.fst ?_ ?_
  · exact PolyTWitness.comp convolution_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.fst
      (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.fst (PolyTWitness.prodMk PolyTWitness.id'.snd.fst PolyTWitness.id'.snd.snd)))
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

theorem product_poly : PolyT product := product_numbered.toPolyT

#print axioms convolution_mass
#print axioms convolution_length
#print axioms product_poly
end GIR.Complexity.PolyTDenseProduct
