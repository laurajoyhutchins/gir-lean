import GIR.Complexity.Composition.PolyTContractionCompiler
import GIR.Complexity.Polynomial.PolyTDenseProduct

/-! The local assignment transition uses the actual table algebra, with
finite assignment pairs and tuple views of the prepared input. -/
namespace GIR.Complexity.PolyTAssignmentFactors
open Groundwork GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTContractionRun PolyTContractionTable PolyTIncidenceProduction PolyTOccupiedCopies
set_option maxHeartbeats 200000
set_option maxRecDepth 4096

abbrev Assignment := List (Nat × Bool)
abbrev AlgebraData := Nat × Nat × Nat × List Nat × TableData
abbrev LinearData := AlgebraData × List Mask × Hints × Assignment
abbrev LinearInput := LinearData × Bool × IncidenceData

def assigned (p : Assignment × Nat) : Bool := p.1.any fun q => q.1 == p.2 && q.2
theorem assigned_poly : PolyT assigned := by
  unfold assigned
  fun_prop

def asAlgebra (p : AlgebraData) := algebra p.1 p.2.1 p.2.2.2.1 p.2.2.2.2

def scalarData (p : AlgebraData × Int) : TableData := scalar p.1.2.1 p.1.2.2.1 p.2 p.1.2.2.2.2
theorem scalarData_poly : PolyT scalarData := by
  unfold scalarData
  exact PolyT.comp (g := fun p : AlgebraData × Int => (p.1.2.1,p.1.2.2.1,p.2,p.1.2.2.2.2)) scalar_poly (by fun_prop)

def productData (p : AlgebraData × List TableData) : TableData :=
  PolyTDenseProduct.product (p.1.1,p.1.2.2.2.1,scalarData (p.1,1),p.2)
theorem productData_poly : PolyT productData := by
  unfold productData
  have h := PolyT.comp (g := fun p : AlgebraData × List TableData => (p.1,(1:Int))) scalarData_poly (PolyT.prodMk PolyT.id'.fst (PolyT.const 1))
  exact PolyT.comp PolyTDenseProduct.product_poly (PolyT.prodMk PolyT.id'.fst.fst (PolyT.prodMk PolyT.id'.fst.snd.snd.snd.fst (PolyT.prodMk h PolyT.id'.snd)))

theorem productData_eq (p : AlgebraData) (xs : List TableData) :
    productData (p,xs) = (asAlgebra p).product p.2.2.1 xs := rfl

theorem addData_poly : PolyT (fun p : TableData × TableData => PolyTContractionTable.add p.1 p.2) := by
  unfold PolyTContractionTable.add
  have h : PolyT (fun p : TableData × TableData => (p.1.zip p.2).map fun q => q.1+q.2) := by fun_prop
  exact h.congr (fun p => List.map_zip_eq_zipWith)
theorem negData_poly : PolyT PolyTContractionTable.neg := by
  unfold PolyTContractionTable.neg
  exact PolyT.map (f := fun (_ : TableData) z => -z) (PolyT.negZ PolyT.id'.snd) PolyT.id'

def insertData (p : AlgebraData × TermData × TableData) : TableData :=
  insert p.1.1 p.1.2.1 p.1.2.2.2.1 p.2.1.2.2 p.2.1.2.1 p.2.2
theorem insertData_poly : PolyT insertData := by
  unfold insertData
  exact PolyT.comp (g := fun p : AlgebraData × TermData × TableData => ((p.1.1,p.1.2.1,p.1.2.2.2.1,p.2.1.2.2),p.2.1.2.1,p.2.2)) insert_poly (by fun_prop)

def initialLinear (p : LinearInput) : TableData := scalarData (p.1.1,
  bif p.2.1 then 0 else PolyTAdviceConstant.callback (p.1.2.1,p.1.2.2.1,p.2.2.2.1,p.2.2.2.2.1))
theorem initialLinear_poly : PolyT initialLinear := by
  have h : PolyT (fun p : LinearInput => PolyTAdviceConstant.callback
      (p.1.2.1,p.1.2.2.1,p.2.2.2.1,p.2.2.2.2.1)) :=
    PolyT.comp (g := fun p : LinearInput => (p.1.2.1,p.1.2.2.1,p.2.2.2.1,p.2.2.2.2.1)) PolyTAdviceConstant.callback_poly (by fun_prop)
  unfold initialLinear
  exact PolyT.comp scalarData_poly (PolyT.prodMk PolyT.id'.fst.fst (PolyT.cond' PolyT.id'.snd.fst (PolyT.const 0) h))

def linearUpdate (p : LinearInput) (acc : TableData) (t : TermData) : TableData :=
  bif (t.2.2.getD p.1.1.2.1 0 != 0) == p.2.1 && assigned (p.1.2.2.2,t.1) then
    insertData (p.1.1,t,acc) else acc

theorem linearUpdate_poly : PolyT (fun p : LinearInput × TableData × TermData => linearUpdate p.1 p.2.1 p.2.2) := by
  unfold linearUpdate
  have h : PolyT (fun p : LinearInput × TableData × TermData => assigned (p.1.1.2.2.2,p.2.2.1)) :=
    PolyT.comp assigned_poly (by fun_prop)
  have hg : PolyT (fun p : LinearInput × TableData × TermData =>
      (p.2.2.2.2.getD p.1.1.1.2.1 0 != 0) == p.1.2.1) := by fun_prop
  have hi : PolyT (fun p : LinearInput × TableData × TermData => insertData (p.1.1.1,p.2.2,p.2.1)) :=
    PolyT.comp insertData_poly (by fun_prop)
  exact PolyT.cond' (PolyT.and' hg h) hi PolyT.id'.snd.fst

def linearData (p : LinearInput) : TableData :=
  p.2.2.2.2.2.2.foldl (linearUpdate p) (initialLinear p)

theorem linearData_poly : PolyT linearData := by
  unfold linearData
  refine PolyT.foldl_add (g := linearUpdate) (by fun_prop) initialLinear_poly linearUpdate_poly
    ⟨fun n => n+len (1:Int), PB.id'.add (PB.const _), ?_⟩
  intro p acc t ht
  have hm := len_le_of_mem ht
  have h := PolyTDenseConvolution.applyPair_len
    (insertTarget p.1.1.1 p.1.1.2.1 p.1.1.2.2.2.1 t.2.2) t.2.1 1 acc
  rcases p with ⟨⟨⟨c,a,w,ws,z⟩,keys,eta,asgn⟩,remote,edge,copy,mask,positive,ts⟩
  rcases t with ⟨v,coef,degree⟩
  simp only [len_pair] at hm h ⊢
  change len (bif (degree.getD a 0 != 0) == remote && assigned (asgn,v) then
    GIR.Algebra.DensePairUpdate.applyPair (insertTarget c a ws degree) coef 1 acc else acc) ≤ _
  cases ((degree.getD a 0 != 0) == remote && assigned (asgn,v)) <;> simp only [Bool.cond_true,Bool.cond_false] <;> omega

/-- Exact original marked linear fold, including arbitrary malformed tuple
inputs in the logical total semantics. -/
theorem linearData_eq (p : LinearData) (remote : Bool) (i : IncidenceData)
    (s : Scheme Incidence Hints)
    (hw : s.width = p.1.2.2.1)
    (ht : s.terms (decodeIncidence i) = i.2.2.2.2.map decodeTerm)
    (hc : s.adviceConstant p.2.2.1 (decodeIncidence i) =
      PolyTAdviceConstant.callback (p.2.1,p.2.2.1,i.2.1,i.2.2.1)) :
    linearData (p,remote,i) = linearWith (asAlgebra p.1) s p.2.2.1 p.1.2.1 remote
      (decodeIncidence i) (fun j => assigned (p.2.2.2,j)) := by
  unfold linearData linearWith
  rw [ht,List.foldl_map,hw,hc]
  simp only [initialLinear,scalarData,asAlgebra,algebra,decodeTerm,List.getElem!_eq_getElem?_getD,Bool.cond_eq_ite]
  congr 1
  funext acc t
  simp only [linearUpdate,insertData,List.getD_eq_getElem?_getD,Bool.cond_eq_ite]
  rfl

#print axioms linearData_poly
#print axioms productData_poly
#print axioms linearData_eq
end GIR.Complexity.PolyTAssignmentFactors
