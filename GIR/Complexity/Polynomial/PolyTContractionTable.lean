import GIR.Complexity.Polynomial.PolyTDenseConvolution
import GIR.Counting.DenseContract

/-! Compiler-facing list view of the *existing* dense array algebra. The
zero table and radix weights are constructed by the contraction allocator;
they are not free input to the public counter. The relation includes the
physical shape, so a truncated or oversized table cannot pass transport. -/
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

def Related (c a : Nat) (xs : TableData) (ys : Array Int) : Prop :=
  xs = ys.toList ∧ ys.size = cells c a

theorem insert_array (c a : Nat) (e : Exponent) (v : Int) (xs : Array Int) :
    insert c a (radixWeights c a) e v xs.toList = (scatterTerm c a xs (e,v)).toList := by
  unfold insert scatterTerm
  rw [insertTarget_eq]
  cases h : (project c a e).map (index c a) <;>
    simp [h, applyPair, scatterStep, Array.toList_modify]

theorem scalar_array (c a w : Nat) (v : Int) :
    scalar a w v (zeroArray c a).toList = (scalarArray c a w v).toList := by
  have h := insert_array c a (List.replicate w 0) v (zeroArray c a)
  simpa only [insert,insertTarget_eq,scalarTarget,scalar,scalarArray] using h

theorem add_array (c a : Nat) (xs ys : Array Int)
    (hx : xs.size = cells c a) (hy : ys.size = cells c a) :
    add xs.toList ys.toList = (addArray c a xs ys).toList := by
  apply List.ext_getElem
  · simp [add,addArray,hx,hy]
  · intro i hi hj
    have hix : i < xs.size := by simpa [addArray,hx] using hj
    have hiy : i < ys.size := by simpa [addArray,hy] using hj
    simp [add,addArray,arrayRead, List.getElem_zipWith, Array.getElem?_eq_getElem hix,
      Array.getElem?_eq_getElem hiy]

theorem neg_array (c a : Nat) (xs : Array Int) (hx : xs.size = cells c a) :
    neg xs.toList = (negArray c a xs).toList := by
  apply List.ext_getElem
  · simp [neg,negArray,hx]
  · intro i hi hj
    have hix : i < xs.size := by simpa [negArray,hx] using hj
    simp [neg,negArray,arrayRead,Array.getElem?_eq_getElem hix]
    rfl

theorem algebra_related (c a : Nat) (ws : List Nat) (zero : TableData)
    (hw : ws = radixWeights c a) (hz : zero = (zeroArray c a).toList) :
    Interpretation (algebra c a ws zero) (denseArrayAlgebra c a) (Related c a) := by
  subst ws
  subst zero
  constructor
  · exact ⟨rfl, by simp [denseArrayAlgebra,zeroArray]⟩
  · intro w v
    exact ⟨scalar_array _ _ _ _, by simp [denseArrayAlgebra,scalarArray,scatterTerm,scatterStep_size,zeroArray]⟩
  · intro e v xs ys h
    rw [h.1]
    exact ⟨insert_array _ _ _ _ _, by simpa [denseArrayAlgebra,scatterTerm,scatterStep_size] using h.2⟩
  · intro xs ys us vs h₁ h₂
    rw [h₁.1,h₂.1]
    exact ⟨add_array _ _ _ _ h₁.2 h₂.2, by simp [denseArrayAlgebra,addArray]⟩
  · intro xs ys h
    rw [h.1]
    exact ⟨neg_array _ _ _ h.2, by simp [denseArrayAlgebra,negArray]⟩
  · intro xs ys us vs h₁ h₂
    rw [h₁.1,h₂.1]
    exact ⟨convolution_array _ _ _ _ h₁.2 h₂.2,scatter_size _ _ _ _⟩

abbrev TargetInput := Nat × Nat × List Nat × Exponent

theorem insertTarget_poly : PolyT (fun p : TargetInput => insertTarget p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hg : PolyT (fun p : TargetInput => decide (p.2.1 < p.2.2.2.length ∧ p.2.2.2.getD p.2.1 0 ≤ p.1)) := by fun_prop
  have hw : PolyT (fun p : TargetInput => (p.2.2.1.zip p.2.2.2).map fun q => min (p.1+1) q.2 * q.1) := by
    apply PolyT.map (f:=fun (p : TargetInput) (q : Nat × Nat) => min (p.1+1) q.2*q.1)
    · fun_prop
    · fun_prop
  have hs := PolyT.add (PolyT.sum hw) (show PolyT (fun p : TargetInput => p.2.2.2.getD p.2.1 0) by fun_prop)
  exact (PolyT.cond' hg (PolyT.some' hs) (PolyT.const none)).congr (fun p => by
    unfold insertTarget
    split <;> rename_i h
    · have hd : decide (p.2.1 < p.2.2.2.length ∧ p.2.2.2.getD p.2.1 0 ≤ p.1) = true := decide_eq_true h
      rw [hd]
      rfl
    · have hd : decide (p.2.1 < p.2.2.2.length ∧ p.2.2.2.getD p.2.1 0 ≤ p.1) = false := decide_eq_false h
      rw [hd]
      rfl)

abbrev InsertInput := TargetInput × Int × TableData

theorem insert_poly : PolyT (fun p : InsertInput => insert p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2) := by
  unfold insert
  exact PolyT.comp update_poly (PolyT.prodMk (PolyT.comp insertTarget_poly PolyT.id'.fst)
    (PolyT.prodMk PolyT.id'.snd.fst (PolyT.prodMk (PolyT.const 1) PolyT.id'.snd.snd)))

theorem scalar_poly : PolyT (fun p : Nat × Nat × Int × TableData => scalar p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have ht : PolyT (fun p : Nat × Nat × Int × TableData => if p.1 < p.2.1 then some (0 : Nat) else none) := by fun_prop
  exact PolyT.comp update_poly (PolyT.prodMk ht (PolyT.prodMk PolyT.id'.snd.snd.fst (PolyT.prodMk (PolyT.const 1) PolyT.id'.snd.snd.snd)))

#print axioms insertTarget_eq
#print axioms algebra_related
#print axioms insertTarget_poly
#print axioms insert_poly
#print axioms scalar_poly
end GIR.Complexity.PolyTContractionTable
