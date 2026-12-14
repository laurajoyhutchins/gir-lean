import GIR.Complexity.Polynomial.PolyTDenseConvolution
import GIR.Counting.PolynomialInterpretation
import GIR.Complexity.Composition.PolyTWitnessDerived

/-! Direct interpretation of the actual compiler list algebra in the bounded
ownership quotient. The zero table and radix weights are constructed by
the contraction allocator; the relation includes the exact physical shape. -/
namespace GIR.Complexity.PolyTContractionTable
open Groundwork GIR.Algebra GIR.Algebra.OwnershipQuotient GIR.Algebra.DensePairUpdate
open PolyTDensePair PolyTDenseConvolution
set_option maxHeartbeats 1000000

abbrev TableData := List Int

/-- The explicit weight list is built once by the contraction allocator.
Target generation scans at most the supplied exponent and weight lists;
there is no unary expansion of the binary axis or cap. -/
def insertTarget (c a : Nat) (ws : List Nat) (e : Exponent) : Option Nat :=
  if a < e.length ∧ e.getD a 0 ≤ c then
    some (((ws.zip e).map fun p => min (c+1) p.2 * p.1).sum + e.getD a 0)
  else none

theorem insertTarget_eq (c a : Nat) (e : Exponent) :
    insertTarget c a (radixWeights c a) e = (project c a e).map (index c a) := by
  induction a generalizing e with
  | zero =>
    cases e with
    | nil => rfl
    | cons d ds => simp [insertTarget,radixWeights,project,index,List.getD_eq_getElem?_getD]
  | succ a ih =>
    cases e with
    | nil => rfl
    | cons d ds =>
      have h := ih ds
      have he : insertTarget c (a+1) (radixWeights c (a+1)) (d::ds) =
          (insertTarget c a (radixWeights c a) ds).map (fun j => min (c+1) d*cells c a+j) := by
        unfold insertTarget
        simp only [List.length_cons,Nat.add_lt_add_iff_right,List.getD_eq_getElem?_getD,
          List.getElem?_cons_succ,radixWeights,List.zip_cons_cons,List.map_cons,List.sum_cons]
        split <;> simp_all [Nat.add_assoc]
      rw [he,h,project]
      cases project c a ds <;> simp [index]

def insert (c a : Nat) (ws : List Nat) (e : Exponent) (v : Int) (xs : TableData) : TableData :=
  applyPair (insertTarget c a ws e) v 1 xs

def add (xs ys : TableData) : TableData := List.zipWith (·+·) xs ys

def neg (xs : TableData) : TableData := xs.map Int.neg

def scalar (a w : Nat) (z : Int) (zero : TableData) : TableData :=
  applyPair (if a < w then some 0 else none) z 1 zero

def algebra (c a : Nat) (ws : List Nat) (zero : TableData) : MarkedAlgebra TableData :=
  ⟨zero,fun w z => scalar a w z zero,insert c a ws,add,neg,
    fun xs ys => convolution (c,ws,xs,ys)⟩

private theorem scalarTarget (c a w : Nat) :
    (project c a (List.replicate w 0)).map (index c a) = (if a < w then some 0 else none) := by
  induction a generalizing w with
  | zero => cases w <;> simp [project,index,List.replicate_succ]
  | succ a ih =>
    cases w with
    | zero => rfl
    | succ w =>
      rw [List.replicate_succ,project]
      have h := ih w
      cases hp : project c a (List.replicate w 0) <;>
        simp [hp,index] at h ⊢
      all_goals exact h

/-- All six operations of the actual compiler algebra refine the sparse
marked algebra directly through the bounded quotient. -/
theorem algebra_list_refines (c a : Nat) (ws : List Nat) (zero : TableData)
    (hw : ws = radixWeights c a) (hz : zero = List.replicate (cells c a) 0) :
    Interpretation sparseAlgebra (algebra c a ws zero) (ListRefines c a) := by
  subst ws
  subst zero
  constructor
  · exact list_zero_refines c a
  · intro w z
    have h := list_insert_refines c a (List.replicate w 0) z [] _ (list_zero_refines c a)
    rw [scalarTarget] at h
    exact h
  · intro e z p xs hp
    change ListRefines c a (insertTerm e z p) (applyPair (insertTarget c a (radixWeights c a) e) z 1 xs)
    rw [insertTarget_eq]
    exact list_insert_refines c a e z p xs hp
  · intro p xs q ys hp hq
    exact list_add_refines c a p q xs ys hp hq
  · intro p xs hp
    exact list_neg_refines c a p xs hp
  · intro p xs q ys hp hq
    change ListRefines c a (GIR.Algebra.mul p q) (convolution (c,radixWeights c a,xs,ys))
    rw [convolution_value]
    exact list_mul_refines c a p q xs ys hp hq

abbrev TargetInput := Nat × Nat × List Nat × Exponent

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def insertTarget_numbered : PolyTWitness (fun p : TargetInput => insertTarget p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let hg : PolyTWitness (fun p : TargetInput => decide (p.2.1 < p.2.2.2.length ∧ p.2.2.2.getD p.2.1 0 ≤ p.1)) := by numbered_fun
  let hw : PolyTWitness (fun p : TargetInput => (p.2.2.1.zip p.2.2.2).map fun q => min (p.1+1) q.2 * q.1) := by
    apply PolyTWitness.map (f:=fun (p : TargetInput) (q : Nat × Nat) => min (p.1+1) q.2*q.1)
    · numbered_fun
    · numbered_fun
  let hs := PolyTWitness.add (PolyTWitness.sum hw) (show PolyTWitness (fun p : TargetInput => p.2.2.2.getD p.2.1 0) by numbered_fun)
  exact (PolyTWitness.cond' hg (PolyTWitness.some' hs) (PolyTWitness.const none)).congr (fun p => by
    unfold insertTarget
    split <;> rename_i h
    · have hd : decide (p.2.1 < p.2.2.2.length ∧ p.2.2.2.getD p.2.1 0 ≤ p.1) = true := decide_eq_true h
      rw [hd]
      rfl
    · have hd : decide (p.2.1 < p.2.2.2.length ∧ p.2.2.2.getD p.2.1 0 ≤ p.1) = false := decide_eq_false h
      rw [hd]
      rfl)

theorem insertTarget_poly : PolyT (fun p : TargetInput => insertTarget p.1 p.2.1 p.2.2.1 p.2.2.2) := insertTarget_numbered.toPolyT

abbrev InsertInput := TargetInput × Int × TableData

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def insert_numbered : PolyTWitness (fun p : InsertInput => insert p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2) := by
  unfold insert
  exact PolyTWitness.comp update_numbered (PolyTWitness.prodMk (PolyTWitness.comp insertTarget_numbered PolyTWitness.id'.fst)
    (PolyTWitness.prodMk PolyTWitness.id'.snd.fst (PolyTWitness.prodMk (PolyTWitness.const 1) PolyTWitness.id'.snd.snd)))

theorem insert_poly : PolyT (fun p : InsertInput => insert p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2) := insert_numbered.toPolyT

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def scalar_numbered : PolyTWitness (fun p : Nat × Nat × Int × TableData => scalar p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let ht : PolyTWitness (fun p : Nat × Nat × Int × TableData => if p.1 < p.2.1 then some (0 : Nat) else none) := by numbered_fun
  exact PolyTWitness.comp update_numbered (PolyTWitness.prodMk ht (PolyTWitness.prodMk PolyTWitness.id'.snd.snd.fst (PolyTWitness.prodMk (PolyTWitness.const 1) PolyTWitness.id'.snd.snd.snd)))

theorem scalar_poly : PolyT (fun p : Nat × Nat × Int × TableData => scalar p.1 p.2.1 p.2.2.1 p.2.2.2) := scalar_numbered.toPolyT

#print axioms insertTarget_eq
#print axioms algebra_list_refines
#print axioms insertTarget_poly
#print axioms insert_poly
#print axioms scalar_poly
end GIR.Complexity.PolyTContractionTable
