import GIR.Complexity.Composition.PolyTAssignmentCompiler
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedContractionCompiler
import GIR.Complexity.Composition.NumberedDenseProduct
import GIR.Complexity.Composition.NumberedAdviceConstant

/-! Numbered counterparts of the existing compiler certificates. -/
namespace GIR.Complexity.PolyTAssignmentFactors
open Groundwork GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTContractionRun PolyTContractionTable PolyTIncidenceProduction PolyTOccupiedCopies
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def assigned_numbered : NumberedPolyTWitness assigned := by
  unfold assigned
  numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def scalarData_numbered : NumberedPolyTWitness scalarData := by
  unfold scalarData
  exact NumberedPolyTWitness.comp (g := fun p : AlgebraData × Int => (p.1.2.1,p.1.2.2.1,p.2,p.1.2.2.2.2)) scalar_numbered (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def productData_numbered : NumberedPolyTWitness productData := by
  unfold productData
  let h := NumberedPolyTWitness.comp (g := fun p : AlgebraData × List TableData => (p.1,(1:Int))) scalarData_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst (NumberedPolyTWitness.const 1))
  exact NumberedPolyTWitness.comp PolyTDenseProduct.product_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.fst (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.snd.snd.snd.fst (NumberedPolyTWitness.prodMk h NumberedPolyTWitness.id'.snd)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def addData_numbered : NumberedPolyTWitness (fun p : TableData × TableData => PolyTContractionTable.add p.1 p.2) := by
  unfold PolyTContractionTable.add
  let h : NumberedPolyTWitness (fun p : TableData × TableData => (p.1.zip p.2).map fun q => q.1+q.2) := by numbered_fun
  exact h.congr (fun p => List.map_zip_eq_zipWith)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def negData_numbered : NumberedPolyTWitness PolyTContractionTable.neg := by
  unfold PolyTContractionTable.neg
  exact NumberedPolyTWitness.map (f := fun (_ : TableData) z => -z) (NumberedPolyTWitness.negZ NumberedPolyTWitness.id'.snd) NumberedPolyTWitness.id'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def insertData_numbered : NumberedPolyTWitness insertData := by
  unfold insertData
  exact NumberedPolyTWitness.comp (g := fun p : AlgebraData × TermData × TableData => ((p.1.1,p.1.2.1,p.1.2.2.2.1,p.2.1.2.2),p.2.1.2.1,p.2.2)) insert_numbered (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def initialLinear_numbered : NumberedPolyTWitness initialLinear := by
  let h : NumberedPolyTWitness (fun p : LinearInput => PolyTAdviceConstant.callback
      (p.1.2.1,p.1.2.2.1,p.2.2.2.1,p.2.2.2.2.1)) :=
    NumberedPolyTWitness.comp (g := fun p : LinearInput => (p.1.2.1,p.1.2.2.1,p.2.2.2.1,p.2.2.2.2.1)) PolyTAdviceConstant.callback_numbered (by numbered_fun)
  unfold initialLinear
  exact NumberedPolyTWitness.comp scalarData_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst.fst (NumberedPolyTWitness.cond' NumberedPolyTWitness.id'.snd.fst (NumberedPolyTWitness.const 0) h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def linearUpdate_numbered : NumberedPolyTWitness (fun p : LinearInput × TableData × TermData => linearUpdate p.1 p.2.1 p.2.2) := by
  unfold linearUpdate
  let h : NumberedPolyTWitness (fun p : LinearInput × TableData × TermData => assigned (p.1.1.2.2.2,p.2.2.1)) :=
    NumberedPolyTWitness.comp assigned_numbered (by numbered_fun)
  let hg : NumberedPolyTWitness (fun p : LinearInput × TableData × TermData =>
      (p.2.2.2.2.getD p.1.1.1.2.1 0 != 0) == p.1.2.1) := by numbered_fun
  let hi : NumberedPolyTWitness (fun p : LinearInput × TableData × TermData => insertData (p.1.1.1,p.2.2,p.2.1)) :=
    NumberedPolyTWitness.comp insertData_numbered (by numbered_fun)
  exact NumberedPolyTWitness.cond' (NumberedPolyTWitness.and' hg h) hi NumberedPolyTWitness.id'.snd.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def linearData_numbered : NumberedPolyTWitness linearData := by
  unfold linearData
  refine NumberedPolyTWitness.foldlAddBound (g := linearUpdate) (by numbered_fun) initialLinear_numbered linearUpdate_numbered
    ⟨fun n => n+len (1:Int), PBWitness.id'.add (PBWitness.const _), ?_⟩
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

end GIR.Complexity.PolyTAssignmentFactors
