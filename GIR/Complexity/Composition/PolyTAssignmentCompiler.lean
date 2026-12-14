import GIR.Complexity.Composition.PolyTContractionCompiler
import GIR.Complexity.Composition.NumberedDenseProduct
import GIR.Complexity.Composition.NumberedContractionTable
import GIR.Complexity.Geography.PolyTHintVector
import GIR.Complexity.Composition.PolyTDenseTraversalCompiler

/-! Certified local assignment transition: marked linear and clause factors,
local hint checks, and the compiler for the concrete contraction. All views
are computed from the same encoded input. -/
namespace GIR.Complexity.PolyTAssignmentFactors
open Groundwork GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTContractionRun PolyTContractionTable PolyTIncidenceProduction PolyTOccupiedCopies
set_option maxRecDepth 4096

section LinearFactors

abbrev Assignment := List (Nat × Bool)
abbrev AlgebraData := Nat × Nat × Nat × List Nat × TableData
abbrev LinearData := AlgebraData × List Mask × Hints × Assignment
abbrev LinearInput := LinearData × Bool × IncidenceData

def assigned (p : Assignment × Nat) : Bool := p.1.any fun q => q.1 == p.2 && q.2
set_option maxHeartbeats 8000000 in
def assigned_numbered : PolyTWitness assigned := by
  unfold assigned
  numbered_fun

theorem assigned_poly : PolyT assigned := assigned_numbered.toPolyT

def asAlgebra (p : AlgebraData) := algebra p.1 p.2.1 p.2.2.2.1 p.2.2.2.2

def scalarData (p : AlgebraData × Int) : TableData := scalar p.1.2.1 p.1.2.2.1 p.2 p.1.2.2.2.2
set_option maxHeartbeats 8000000 in
def scalarData_numbered : PolyTWitness scalarData := by
  unfold scalarData
  exact PolyTWitness.comp (g := fun p : AlgebraData × Int => (p.1.2.1,p.1.2.2.1,p.2,p.1.2.2.2.2)) scalar_numbered (by numbered_fun)

theorem scalarData_poly : PolyT scalarData := scalarData_numbered.toPolyT

def productData (p : AlgebraData × List TableData) : TableData :=
  PolyTDenseProduct.product (p.1.1,p.1.2.2.2.1,scalarData (p.1,1),p.2)
set_option maxHeartbeats 8000000 in
def productData_numbered : PolyTWitness productData := by
  unfold productData
  let h := PolyTWitness.comp (g := fun p : AlgebraData × List TableData => (p.1,(1:Int))) scalarData_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst (PolyTWitness.const 1))
  exact PolyTWitness.comp PolyTDenseProduct.product_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.fst (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.snd.snd.fst (PolyTWitness.prodMk h PolyTWitness.id'.snd)))

theorem productData_poly : PolyT productData := productData_numbered.toPolyT

theorem productData_eq (p : AlgebraData) (xs : List TableData) :
    productData (p,xs) = (asAlgebra p).product p.2.2.1 xs := rfl

set_option maxHeartbeats 8000000 in
def addData_numbered : PolyTWitness (fun p : TableData × TableData => PolyTContractionTable.add p.1 p.2) := by
  unfold PolyTContractionTable.add
  let h : PolyTWitness (fun p : TableData × TableData => (p.1.zip p.2).map fun q => q.1+q.2) := by numbered_fun
  exact h.congr (fun p => List.map_zip_eq_zipWith)

theorem addData_poly : PolyT (fun p : TableData × TableData => PolyTContractionTable.add p.1 p.2) := addData_numbered.toPolyT

set_option maxHeartbeats 8000000 in
def negData_numbered : PolyTWitness PolyTContractionTable.neg := by
  unfold PolyTContractionTable.neg
  exact PolyTWitness.map (f := fun (_ : TableData) z => -z) (PolyTWitness.negZ PolyTWitness.id'.snd) PolyTWitness.id'

theorem negData_poly : PolyT PolyTContractionTable.neg := negData_numbered.toPolyT

def insertData (p : AlgebraData × TermData × TableData) : TableData :=
  insert p.1.1 p.1.2.1 p.1.2.2.2.1 p.2.1.2.2 p.2.1.2.1 p.2.2
set_option maxHeartbeats 8000000 in
def insertData_numbered : PolyTWitness insertData := by
  unfold insertData
  exact PolyTWitness.comp (g := fun p : AlgebraData × TermData × TableData => ((p.1.1,p.1.2.1,p.1.2.2.2.1,p.2.1.2.2),p.2.1.2.1,p.2.2)) insert_numbered (by numbered_fun)

theorem insertData_poly : PolyT insertData := insertData_numbered.toPolyT

def initialLinear (p : LinearInput) : TableData := scalarData (p.1.1,
  bif p.2.1 then 0 else PolyTAdviceConstant.callback (p.1.2.1,p.1.2.2.1,p.2.2.2.1,p.2.2.2.2.1))
set_option maxHeartbeats 8000000 in
def initialLinear_numbered : PolyTWitness initialLinear := by
  let h : PolyTWitness (fun p : LinearInput => PolyTAdviceConstant.callback
      (p.1.2.1,p.1.2.2.1,p.2.2.2.1,p.2.2.2.2.1)) :=
    PolyTWitness.comp (g := fun p : LinearInput => (p.1.2.1,p.1.2.2.1,p.2.2.2.1,p.2.2.2.2.1)) PolyTAdviceConstant.callback_numbered (by numbered_fun)
  unfold initialLinear
  exact PolyTWitness.comp scalarData_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.fst (PolyTWitness.cond' PolyTWitness.id'.snd.fst (PolyTWitness.const 0) h))

theorem initialLinear_poly : PolyT initialLinear := initialLinear_numbered.toPolyT

def linearUpdate (p : LinearInput) (acc : TableData) (t : TermData) : TableData :=
  bif (t.2.2.getD p.1.1.2.1 0 != 0) == p.2.1 && assigned (p.1.2.2.2,t.1) then
    insertData (p.1.1,t,acc) else acc

set_option maxHeartbeats 8000000 in
def linearUpdate_numbered : PolyTWitness (fun p : LinearInput × TableData × TermData => linearUpdate p.1 p.2.1 p.2.2) := by
  unfold linearUpdate
  let h : PolyTWitness (fun p : LinearInput × TableData × TermData => assigned (p.1.1.2.2.2,p.2.2.1)) :=
    PolyTWitness.comp assigned_numbered (by numbered_fun)
  let hg : PolyTWitness (fun p : LinearInput × TableData × TermData =>
      (p.2.2.2.2.getD p.1.1.1.2.1 0 != 0) == p.1.2.1) := by numbered_fun
  let hi : PolyTWitness (fun p : LinearInput × TableData × TermData => insertData (p.1.1.1,p.2.2,p.2.1)) :=
    PolyTWitness.comp insertData_numbered (by numbered_fun)
  exact PolyTWitness.cond' (PolyTWitness.and' hg h) hi PolyTWitness.id'.snd.fst

theorem linearUpdate_poly : PolyT (fun p : LinearInput × TableData × TermData => linearUpdate p.1 p.2.1 p.2.2) := linearUpdate_numbered.toPolyT

def linearData (p : LinearInput) : TableData :=
  p.2.2.2.2.2.2.foldl (linearUpdate p) (initialLinear p)

set_option maxHeartbeats 8000000 in
def linearData_numbered : PolyTWitness linearData := by
  unfold linearData
  refine PolyTWitness.foldlAddBound (g := linearUpdate) (by numbered_fun) initialLinear_numbered linearUpdate_numbered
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

theorem linearData_poly : PolyT linearData := linearData_numbered.toPolyT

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
end LinearFactors

section MarkedClauses

abbrev Selected := List (IncidenceData × Bool)
abbrev FactorInput := LinearData × IncidenceData × Bool
abbrev ClauseInput := LinearData × Selected × Nat

def factorData (p : FactorInput) : TableData :=
  let a := p.1.1
  let i := p.2.1
  let positive := i.2.2.2.1
  bif p.2.2 then scalarData (a,bif positive then -1 else 1) else
    let l := linearData (p.1,false,i)
    bif positive then PolyTContractionTable.add (scalarData (a,1)) (PolyTContractionTable.neg l) else l

set_option maxHeartbeats 8000000 in
def factorData_numbered : PolyTWitness factorData := by
  let a : PolyTWitness (fun p : FactorInput => p.1.1) := PolyTWitness.id'.fst.fst
  let positive : PolyTWitness (fun p : FactorInput => p.2.1.2.2.2.1) := PolyTWitness.id'.snd.fst.snd.snd.snd.fst
  have h₁ : PolyTWitness (fun p : FactorInput => scalarData (p.1.1,bif p.2.1.2.2.2.1 then -1 else 1)) :=
    PolyTWitness.comp scalarData_numbered (PolyTWitness.prodMk a (PolyTWitness.cond' positive (PolyTWitness.const (-1:Int)) (PolyTWitness.const 1)))
  have h₂ : PolyTWitness (fun p : FactorInput => linearData (p.1,false,p.2.1)) :=
    PolyTWitness.comp linearData_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst (PolyTWitness.prodMk (PolyTWitness.const false) PolyTWitness.id'.snd.fst))
  have h₃ : PolyTWitness (fun p : FactorInput => scalarData (p.1.1,1)) :=
    PolyTWitness.comp scalarData_numbered (PolyTWitness.prodMk a (PolyTWitness.const 1))
  have h₄ := PolyTWitness.comp addData_numbered (PolyTWitness.prodMk h₃ (PolyTWitness.comp negData_numbered h₂))
  exact PolyTWitness.cond' PolyTWitness.id'.snd.snd h₁ (PolyTWitness.cond' positive h₄ h₂)

theorem factorData_poly : PolyT factorData := factorData_numbered.toPolyT

def clauseIncidences (p : ClauseInput) : Selected := p.2.1.filter fun e => e.1.1.1 == p.2.2

set_option maxHeartbeats 8000000 in
def clauseIncidences_numbered : PolyTWitness clauseIncidences := by
  unfold clauseIncidences
  exact PolyTWitness.filter (f := fun (p : ClauseInput) (e : IncidenceData × Bool) => e.1.1.1 == p.2.2)
    (PolyTWitness.beq' PolyTWitness.id'.snd.fst.fst.fst PolyTWitness.id'.fst.snd.snd) PolyTWitness.id'.snd.fst

theorem clauseIncidences_poly : PolyT clauseIncidences := clauseIncidences_numbered.toPolyT

def clauseData (p : ClauseInput) : TableData :=
  let ins := clauseIncidences p
  let v := PolyTContractionTable.neg (productData (p.1.1,ins.map fun e => factorData (p.1,e)))
  bif ins.any Prod.snd then v else PolyTContractionTable.add (scalarData (p.1.1,1)) v

set_option maxHeartbeats 8000000 in
def clauseData_numbered : PolyTWitness clauseData := by
  have h₁ : PolyTWitness (fun p : ClauseInput => (clauseIncidences p).map fun e => factorData (p.1,e)) :=
    PolyTWitness.map (f := fun (p : ClauseInput) e => factorData (p.1,e))
      (PolyTWitness.comp factorData_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.fst PolyTWitness.id'.snd)) clauseIncidences_numbered
  have h₂ := PolyTWitness.comp negData_numbered (PolyTWitness.comp productData_numbered (PolyTWitness.prodMk (PolyTWitness.id'.fst.fst : PolyTWitness (fun p : ClauseInput => p.1.1)) h₁))
  have h₃ := PolyTWitness.comp scalarData_numbered (PolyTWitness.prodMk (PolyTWitness.id'.fst.fst : PolyTWitness (fun p : ClauseInput => p.1.1)) (PolyTWitness.const 1))
  have h₄ := PolyTWitness.comp addData_numbered (PolyTWitness.prodMk h₃ h₂)
  exact PolyTWitness.cond' (PolyTWitness.any (f:=fun (_ : ClauseInput) e => e.2) PolyTWitness.id'.snd.snd clauseIncidences_numbered) h₂ h₄

theorem clauseData_poly : PolyT clauseData := clauseData_numbered.toPolyT

/-- A pointwise relation to the original scheme suffices for all marked
factors; the actual prepared input supplies it. -/
def Compatible (p : LinearData) (s : Scheme Incidence Hints) : Prop :=
  s.width = p.1.2.2.1 ∧
  ∀ i : IncidenceData,
    s.terms (decodeIncidence i) = i.2.2.2.2.map decodeTerm ∧
    s.edge (decodeIncidence i) = i.1 ∧
    s.positive (decodeIncidence i) = i.2.2.2.1 ∧
    s.adviceConstant p.2.2.1 (decodeIncidence i) =
      PolyTAdviceConstant.callback (p.2.1,p.2.2.1,i.2.1,i.2.2.1)

set_option maxHeartbeats 300000 in
theorem factorData_eq (p : LinearData) (s : Scheme Incidence Hints) (h : Compatible p s)
    (i : IncidenceData) (b : Bool) : factorData (p,i,b) =
    clauseFactorWith (asAlgebra p.1) s p.2.2.1 p.1.2.1 (fun j => assigned (p.2.2.2,j)) (decodeIncidence i,b) := by
  obtain ⟨hw,h⟩ := h
  obtain ⟨ht,he,hp,hc⟩ := h i
  have hl := linearData_eq p false i s hw ht hc
  unfold factorData clauseFactorWith
  dsimp only
  rw [← hl,hp,hw]
  cases b <;> cases i.2.2.2.1 <;> rfl

def decodeSelected (e : IncidenceData × Bool) : Incidence × Bool := (decodeIncidence e.1,e.2)

set_option maxHeartbeats 300000 in
theorem clauseData_eq (p : LinearData) (s : Scheme Incidence Hints) (h : Compatible p s)
    (xs : Selected) (row : Nat) : clauseData (p,xs,row) =
    clauseWith (asAlgebra p.1) s p.2.2.1 p.1.2.1 row (xs.map decodeSelected) (fun j => assigned (p.2.2.2,j)) := by
  have hf : (xs.map decodeSelected).filter (fun e => (s.edge e.1).1 == row) =
      (clauseIncidences (p,xs,row)).map decodeSelected := by
    rw [List.filter_map]
    unfold clauseIncidences
    dsimp only
    congr 1
    apply List.filter_congr
    intro e _
    simp [decodeSelected, (h.2 e.1).2.1]
  unfold clauseData clauseWith
  dsimp only
  rw [hf,List.map_map,List.any_map,h.1]
  have hm : (clauseIncidences (p,xs,row)).map (fun e => factorData (p,e)) =
      (clauseIncidences (p,xs,row)).map (clauseFactorWith (asAlgebra p.1) s p.2.2.1 p.1.2.1
        (fun j => assigned (p.2.2.2,j)) ∘ decodeSelected) := by
    apply List.map_congr_left
    intro e _
    exact factorData_eq p s h e.1 e.2
  rw [← hm, ← productData_eq]
  change (bif (clauseIncidences (p,xs,row)).any Prod.snd then _ else _) = (if (clauseIncidences (p,xs,row)).any Prod.snd then _ else _)
  cases (clauseIncidences (p,xs,row)).any Prod.snd <;> rfl

#print axioms factorData_poly
#print axioms clauseData_poly
#print axioms factorData_eq
#print axioms clauseData_eq
end MarkedClauses

section LocalChecks

abbrev FullBitsInput := List Address × Assignment

def fullBits (p : FullBitsInput) : List Bool :=
  (List.range p.1.length).map (fun j => assigned (p.2,j))

set_option maxHeartbeats 8000000 in
def fullBits_numbered : PolyTWitness fullBits := by
  unfold fullBits
  exact PolyTWitness.map (f := fun (p : FullBitsInput) j => assigned (p.2,j))
    (PolyTWitness.comp assigned_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.snd PolyTWitness.id'.snd))
    (PolyTWitness.range (PolyTWitness.unary_of_length PolyTWitness.id'.fst))

theorem fullBits_poly : PolyT fullBits := fullBits_numbered.toPolyT

set_option maxHeartbeats 300000 in
theorem fullBits_lookup (p : FullBitsInput) (h : ∀ q ∈ p.2, q.1 < p.1.length) (j : Nat) :
    (fullBits p).getD j false = assigned (p.2,j) := by
  by_cases hj : j < p.1.length
  · unfold fullBits
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hj)]
    simp
  · have he : assigned (p.2,j) = false := by
      cases hh : assigned (p.2,j) with
      | false => rfl
      | true =>
        unfold assigned at hh
        obtain ⟨q,hq,he⟩ := List.any_eq_true.mp hh
        have hh' := (Bool.and_eq_true_iff.mp he).1
        have hq' : q.1 = j := beq_iff_eq.mp hh'
        have hb := h q hq
        omega
    rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simpa [fullBits] using Nat.le_of_not_gt hj)]
    rfl

set_option maxHeartbeats 300000 in
/-- Generalize the existing vector transport only to logical default reads,
which are required by the unconditional PolyT contract. -/
theorem vector_exact (keys : List Mask) (b : List SlotData) (axis : Nat)
    (right : Bool) (bits : List Bool) :
    PolyTHintVector.vector (keys,axis,right,bits,b.map (fun s => (s.2.2.2,s.1.2))) =
      hintVector keys (b.map decodeSlot) (fun j => bits.getD j false)
        (fun s => s.mask[axis]! == right) := by
  unfold PolyTHintVector.vector hintVector
  apply List.map_congr_left
  intro u _
  unfold PolyTHintVector.keyCount
  rw [List.filter_map,List.filter_map,List.length_map,List.length_map]
  congr 1
  congr 1
  apply List.filter_congr
  intro s _
  simp [PolyTHintVector.keep,decodeSlot,List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD]

abbrev CheckContext := List Mask × Hints × Hints × Nat × Nat × List Bool
abbrev VectorQuery := CheckContext × Bool × List SlotData

def vectorFor (p : VectorQuery) : List Int :=
  PolyTHintVector.vector (p.1.1,p.1.2.2.2.1,p.2.1,p.1.2.2.2.2.2,
    p.2.2.map fun s => (s.2.2.2,s.1.2))

set_option maxHeartbeats 8000000 in
def vectorFor_numbered : PolyTWitness vectorFor := by
  unfold vectorFor
  let hs : PolyTWitness (fun p : VectorQuery => p.2.2.map fun s => (s.2.2.2,s.1.2)) :=
    PolyTWitness.map (f:=fun (_ : VectorQuery) (s : SlotData) => (s.2.2.2,s.1.2)) (by numbered_fun) PolyTWitness.id'.snd.snd
  exact PolyTWitness.comp PolyTHintVector.vector_numbered
    (PolyTWitness.prodMk PolyTWitness.id'.fst.fst (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.snd.snd.fst
      (PolyTWitness.prodMk PolyTWitness.id'.snd.fst (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.snd.snd.snd.snd hs))))

theorem vectorFor_poly : PolyT vectorFor := vectorFor_numbered.toPolyT

abbrev BlockInput := CheckContext × (List SlotData × Nat)
abbrev BlockHeadInput := BlockInput × SlotData

def blockHeadCheck (p : BlockHeadInput) : Bool :=
  let ctx := p.1.1
  let b := p.1.2.1
  let i := p.1.2.2
  let s := p.2
  let a := ctx.2.2.2.1
  let color := ctx.2.2.2.2.1
  let l := s.2.2.1.1.getD a 0
  let r := s.2.2.1.2.getD a 0
  let eta := ctx.2.1.getD i []
  let gamma := ctx.2.2.1.getD i []
  (color != l || vectorFor (ctx,false,b) == gamma) &&
    (color != r || PolyTContractionTable.add gamma (vectorFor (ctx,true,b)) == eta)

set_option maxHeartbeats 8000000 in
def blockHeadCheck_numbered : PolyTWitness blockHeadCheck := by
  let C := BlockHeadInput
  let a : PolyTWitness (fun p : C => p.1.1.2.2.2.1) := PolyTWitness.id'.fst.fst.snd.snd.snd.fst
  let color : PolyTWitness (fun p : C => p.1.1.2.2.2.2.1) := PolyTWitness.id'.fst.fst.snd.snd.snd.snd.fst
  let l := PolyTWitness.getD (PolyTWitness.id'.snd.snd.snd.fst.fst : PolyTWitness (fun p : C => p.2.2.2.1.1)) a (PolyTWitness.const 0)
  let r := PolyTWitness.getD (PolyTWitness.id'.snd.snd.snd.fst.snd : PolyTWitness (fun p : C => p.2.2.2.1.2)) a (PolyTWitness.const 0)
  let eta := PolyTWitness.getD (PolyTWitness.id'.fst.fst.snd.fst : PolyTWitness (fun p : C => p.1.1.2.1)) PolyTWitness.id'.fst.snd.snd (PolyTWitness.const [])
  let gamma := PolyTWitness.getD (PolyTWitness.id'.fst.fst.snd.snd.fst : PolyTWitness (fun p : C => p.1.1.2.2.1)) PolyTWitness.id'.fst.snd.snd (PolyTWitness.const [])
  have v (b : Bool) : PolyTWitness (fun p : C => vectorFor (p.1.1,b,p.1.2.1)) :=
    PolyTWitness.comp vectorFor_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.fst (PolyTWitness.prodMk (PolyTWitness.const b) PolyTWitness.id'.fst.snd.fst))
  let h := PolyTWitness.comp addData_numbered (PolyTWitness.prodMk gamma (v true))
  exact PolyTWitness.and' (PolyTWitness.or' (PolyTWitness.not' (PolyTWitness.beq' color l)) (PolyTWitness.beq' (v false) gamma))
    (PolyTWitness.or' (PolyTWitness.not' (PolyTWitness.beq' color r)) (PolyTWitness.beq' h eta))

theorem blockHeadCheck_poly : PolyT blockHeadCheck := blockHeadCheck_numbered.toPolyT

def blockCheck (p : BlockInput) : Bool := p.2.1.head?.elim true (fun s => blockHeadCheck (p,s))

set_option maxHeartbeats 8000000 in
def blockCheck_numbered : PolyTWitness blockCheck := by
  unfold blockCheck
  exact PolyTWitness.optionElim (f:=fun (p : BlockInput) s => blockHeadCheck (p,s))
    (PolyTWitness.head? PolyTWitness.id'.snd.fst) (PolyTWitness.const true) blockHeadCheck_numbered

theorem blockCheck_poly : PolyT blockCheck := blockCheck_numbered.toPolyT

abbrev ChecksInput := CheckContext × List (List SlotData)

def checks (p : ChecksInput) : Bool := p.2.zipIdx.all fun b => blockCheck (p.1,b)

set_option maxHeartbeats 8000000 in
def checks_numbered : PolyTWitness checks := by
  unfold checks
  exact PolyTWitness.all (f:=fun (p : ChecksInput) b => blockCheck (p.1,b))
    (PolyTWitness.comp blockCheck_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst.fst PolyTWitness.id'.snd))
    (PolyTWitness.zipIdx PolyTWitness.id'.snd)

theorem checks_poly : PolyT checks := checks_numbered.toPolyT

set_option maxHeartbeats 300000 in
/-- Exact full local check. It includes the empty block convention and
both sides of every occupied copy. -/
theorem checks_eq (ctx : CheckContext) (bs : List (List SlotData)) (p : Prepared)
    (hk : p.keys = ctx.1) (hb : p.blocks = bs.map (List.map decodeSlot)) :
    checks (ctx,bs) = localChecks p ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2.1
      (fun j => ctx.2.2.2.2.2.getD j false) := by
  unfold checks localChecks
  rw [hk,hb]
  simp only [List.zipIdx_eq_zip_range',List.length_map]
  rw [List.zip_map_left, List.all_map]
  apply List.all_congr rfl
  intro z
  rcases z with ⟨b,i⟩
  cases b with
  | nil => rfl
  | cons s b =>
    have h₁ := vector_exact ctx.1 (s::b) ctx.2.2.2.1 false ctx.2.2.2.2.2
    have h₂ := vector_exact ctx.1 (s::b) ctx.2.2.2.1 true ctx.2.2.2.2.2
    simp only [blockCheck,List.head?_cons,Option.elim_some,blockHeadCheck,vectorFor]
    rw [h₁,h₂]
    simp [decodeSlot,PolyTContractionTable.add,List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD]
    rfl

#print axioms fullBits_lookup
#print axioms fullBits_poly
#print axioms checks_poly
#print axioms checks_eq
end LocalChecks

section AssignmentTransition
open Groundwork.Stepped PolyTPreparationRun PolyTDenseTraversal

abbrev LocalInput := ClusterInput × Mask

def data (x : ContractInput) : PreparedData := x.1.1.1.1.1
set_option maxHeartbeats 8000000 in
def data_numbered : PolyTWitness data := by unfold data; exact PolyTWitness.id'.fst.fst.fst.fst.fst

def unpackData (p : PreparedData × List Nat) : Hints :=
  unpack p.1.2.1.length p.1.2.2.1.length (p.2.map Int.ofNat)
set_option maxHeartbeats 8000000 in
def unpackData_numbered : PolyTWitness unpackData := by
  unfold unpackData
  let h : PolyTWitness (fun p : PreparedData × List Nat => p.2.map Int.ofNat) :=
    PolyTWitness.map (f := fun (_ : PreparedData × List Nat) (j : Nat) => Int.ofNat j) (PolyTWitness.natCast (PolyTWitness.id'.snd : PolyTWitness (fun p : (PreparedData × List Nat) × Nat => p.2))) PolyTWitness.id'.snd
  exact PolyTWitness.comp PolyTAdviceUnpack.unpack_from_keys_numbered
    (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.fst (PolyTWitness.prodMk PolyTWitness.id'.fst.snd.snd.fst h))

def etaData (x : ContractInput) : Hints := unpackData (data x,x.1.1.1.2)
def gammaData (x : ContractInput) : Hints := unpackData (data x,x.1.2)
set_option maxHeartbeats 8000000 in
def etaData_numbered : PolyTWitness etaData :=
  PolyTWitness.comp (g := fun x : ContractInput => (data x,x.1.1.1.2)) unpackData_numbered (PolyTWitness.prodMk data_numbered PolyTWitness.id'.fst.fst.fst.snd)

set_option maxHeartbeats 8000000 in
def gammaData_numbered : PolyTWitness gammaData :=
  PolyTWitness.comp (g := fun x : ContractInput => (data x,x.1.2)) unpackData_numbered (PolyTWitness.prodMk data_numbered PolyTWitness.id'.fst.snd)

set_option maxHeartbeats 400000 in
private theorem etaData_eq (x : ContractInput) : etaData x = eta x := by
  unfold etaData unpackData eta scheme scanView prepared preparedView decodePrepared data
  simp
set_option maxHeartbeats 400000 in
private theorem gammaData_eq (x : ContractInput) : gammaData x = gamma x := by
  unfold gammaData unpackData gamma scheme scanView prepared preparedView decodePrepared data
  simp

def algebraData (x : ClusterInput) : AlgebraData :=
  (cap x.1.1,axis x.1.1,2*(data x.1.1).1.2.1,x.1.2.1,x.1.2.2)
set_option maxHeartbeats 8000000 in
def algebraData_numbered : PolyTWitness algebraData := by
  unfold algebraData
  let hx : PolyTWitness (fun x : ClusterInput => x.1.1) := PolyTWitness.id'.fst.fst
  let hw := PolyTWitness.mul (PolyTWitness.const 2) (PolyTWitness.comp data_numbered hx).fst.snd.fst
  exact PolyTWitness.prodMk (PolyTWitness.comp cap_numbered hx) (PolyTWitness.prodMk (PolyTWitness.comp axis_numbered hx)
    (PolyTWitness.prodMk hw PolyTWitness.id'.fst.snd))

def assignmentPairs (x : LocalInput) : Assignment := (vars x.1).zip x.2
set_option maxHeartbeats 8000000 in
def assignmentPairs_numbered : PolyTWitness assignmentPairs :=
  PolyTWitness.zip (PolyTWitness.comp vars_numbered PolyTWitness.id'.fst) PolyTWitness.id'.snd

def linearContext (x : LocalInput) : LinearData :=
  (algebraData x.1,(data x.1.1.1).2.1,etaData x.1.1.1,assignmentPairs x)
set_option maxHeartbeats 8000000 in
def linearContext_numbered : PolyTWitness linearContext := by
  let hx : PolyTWitness (fun x : LocalInput => x.1.1.1) := PolyTWitness.id'.fst.fst.fst
  exact PolyTWitness.prodMk (PolyTWitness.comp algebraData_numbered PolyTWitness.id'.fst)
    (PolyTWitness.prodMk (PolyTWitness.comp data_numbered hx).snd.fst (PolyTWitness.prodMk (PolyTWitness.comp etaData_numbered hx) assignmentPairs_numbered))

set_option maxHeartbeats 400000 in
private theorem compatible_context (x : LocalInput) : Compatible (linearContext x) (scheme x.1.1.1) := by
  constructor
  · rfl
  · intro i
    refine ⟨rfl,rfl,rfl,?_⟩
    unfold linearContext scheme scanView prepared decodePrepared decodeIncidence PolyTAdviceConstant.callback data
    simp only [List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD]
    rfl

def selectedData (x : ContractInput) : Selected := (data x).2.2.2.1.zip x.2
set_option maxHeartbeats 8000000 in
def selectedData_numbered : PolyTWitness selectedData :=
  PolyTWitness.zip data_numbered.snd.snd.snd.fst PolyTWitness.id'.snd

set_option maxHeartbeats 400000 in
private theorem selectedData_eq (x : ContractInput) : (selectedData x).map decodeSelected = selected x := by
  unfold selectedData selected scheme scanView prepared preparedView decodePrepared data
  rw [List.zip_map_left]
  rfl

def predicateData (x : ContractInput) : List Address := (data x).1.2.2.2.1
set_option maxHeartbeats 8000000 in
def predicateData_numbered : PolyTWitness predicateData := data_numbered.fst.snd.snd.snd.fst

def rowData (x : ClusterInput) : List Nat :=
  (List.range (predicateData x.1.1).length).filter fun j =>
    ((predicateData x.1.1).getD j []).getD (axis x.1.1) 0 == x.2
set_option maxHeartbeats 8000000 in
def rowData_numbered : PolyTWitness rowData := by
  let hp : PolyTWitness (fun x : ClusterInput => predicateData x.1.1) := PolyTWitness.comp predicateData_numbered PolyTWitness.id'.fst.fst
  let ha : PolyTWitness (fun x : ClusterInput => axis x.1.1) := PolyTWitness.comp axis_numbered PolyTWitness.id'.fst.fst
  let hf : PolyTWitness (fun p : ClusterInput × Nat => ((predicateData p.1.1.1).getD p.2 []).getD (axis p.1.1.1) 0 == p.1.2) :=
    PolyTWitness.beq' (PolyTWitness.getD (PolyTWitness.getD (PolyTWitness.comp (g := fun p : ClusterInput × Nat => p.1) hp PolyTWitness.id'.fst) PolyTWitness.id'.snd (PolyTWitness.const []))
      (PolyTWitness.comp (g := fun p : ClusterInput × Nat => p.1) ha PolyTWitness.id'.fst) (PolyTWitness.const 0)) PolyTWitness.id'.fst.snd
  exact PolyTWitness.filter (f := fun (x : ClusterInput) (j : Nat) => ((predicateData x.1.1).getD j []).getD (axis x.1.1) 0 == x.2) hf (PolyTWitness.range (PolyTWitness.unary_of_length hp))

set_option maxHeartbeats 400000 in
private theorem rowData_eq (x : ClusterInput) : rowData x = rows x := by
  unfold rowData rows predicateData data scheme scanView prepared preparedView decodePrepared decodePlacement
  simp only [List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  rfl

def remoteData (x : ClusterInput) : Selected := (selectedData x.1.1).filter fun e =>
  e.2 && ((variableData x.1.1).getD e.1.1.2 []).getD (axis x.1.1) 0 == x.2
set_option maxHeartbeats 8000000 in
def remoteData_numbered : PolyTWitness remoteData := by
  let R := List Address × Nat × Nat × Selected
  let E := IncidenceData × Bool
  let h : PolyTWitness (fun p : R => p.2.2.2.filter fun e =>
      e.2 && ((p.1.getD e.1.1.2 []).getD p.2.1 0 == p.2.2.1)) := by
    let hv : PolyTWitness (fun p : R × E => (p.1.1.getD p.2.1.1.2 []).getD p.1.2.1 0) :=
      PolyTWitness.getD (PolyTWitness.getD PolyTWitness.id'.fst.fst PolyTWitness.id'.snd.fst.fst.snd (PolyTWitness.const [])) PolyTWitness.id'.fst.snd.fst (PolyTWitness.const 0)
    exact PolyTWitness.filter (f:=fun (p : R) (e : E) => e.2 && ((p.1.getD e.1.1.2 []).getD p.2.1 0 == p.2.2.1))
      (PolyTWitness.and' PolyTWitness.id'.snd.snd (PolyTWitness.beq' hv PolyTWitness.id'.fst.snd.snd.fst)) PolyTWitness.id'.snd.snd.snd
  let hv : PolyTWitness (fun x : ClusterInput => variableData x.1.1) := by unfold variableData; numbered_fun
  let ha : PolyTWitness (fun x : ClusterInput => axis x.1.1) := PolyTWitness.comp axis_numbered PolyTWitness.id'.fst.fst
  let hs : PolyTWitness (fun x : ClusterInput => selectedData x.1.1) := PolyTWitness.comp selectedData_numbered PolyTWitness.id'.fst.fst
  exact PolyTWitness.comp (g:=fun x : ClusterInput => (variableData x.1.1,axis x.1.1,x.2,selectedData x.1.1))
    h (PolyTWitness.prodMk hv (PolyTWitness.prodMk ha (PolyTWitness.prodMk PolyTWitness.id'.snd hs)))

set_option maxHeartbeats 400000 in
private theorem remoteData_eq (x : ClusterInput) : (remoteData x).map decodeSelected = remotes x := by
  unfold remotes
  rw [← selectedData_eq,List.filter_map]
  unfold remoteData
  congr 1
  apply List.filter_congr
  intro e _
  unfold scheme scanView prepared preparedView decodePrepared decodePlacement variableData decodeSelected decodeIncidence
  simp only [Function.comp_def,List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  rfl

def checkInput (x : LocalInput) : ChecksInput :=
  let a := x.1.1.1
  (((data a).2.1,etaData a,gammaData a,axis a,x.1.2,fullBits (variableData a,assignmentPairs x)),(data a).2.2.1)
set_option maxHeartbeats 8000000 in
def checkInput_numbered : PolyTWitness checkInput := by
  let hx : PolyTWitness (fun x : LocalInput => x.1.1.1) := PolyTWitness.id'.fst.fst.fst
  let hd := PolyTWitness.comp data_numbered hx
  let hv : PolyTWitness (fun x : LocalInput => variableData x.1.1.1) := by unfold variableData; numbered_fun
  let hb := PolyTWitness.comp fullBits_numbered (PolyTWitness.prodMk hv assignmentPairs_numbered)
  exact PolyTWitness.prodMk (PolyTWitness.prodMk hd.snd.fst (PolyTWitness.prodMk (PolyTWitness.comp etaData_numbered hx)
    (PolyTWitness.prodMk (PolyTWitness.comp gammaData_numbered hx) (PolyTWitness.prodMk (PolyTWitness.comp axis_numbered hx)
      (PolyTWitness.prodMk PolyTWitness.id'.fst.snd hb))))) hd.snd.snd.fst

set_option maxHeartbeats 400000 in
private theorem checkInput_eq (x : LocalInput) : checks (checkInput x) =
    (scheme x.1.1.1).localChecks (eta x.1.1.1) (gamma x.1.1.1) (axis x.1.1.1) x.1.2
      (fun j => assigned (assignmentPairs x,j)) := by
  have h := checks_eq (checkInput x).1 (checkInput x).2 (prepared x.1.1.1) rfl rfl
  rw [h]
  have hb : ∀ q ∈ assignmentPairs x, q.1 < (variableData x.1.1.1).length := by
    intro q hq
    have hm := (List.of_mem_zip hq).1
    rw [← variableIndices_eq] at hm
    exact List.mem_range.mp (List.mem_filter.mp hm).1
  have hf : (fun j => (fullBits (variableData x.1.1.1,assignmentPairs x)).getD j false) =
      (fun j => assigned (assignmentPairs x,j)) := by
    funext j
    exact fullBits_lookup _ hb j
  change localChecks (prepared x.1.1.1) (etaData x.1.1.1) (gammaData x.1.1.1) (axis x.1.1.1) x.1.2 (fun j => (fullBits (variableData x.1.1.1,assignmentPairs x)).getD j false) = _
  rw [etaData_eq,gammaData_eq,hf]
  rfl

def localFactors (x : LocalInput) : List TableData :=
  (rowData x.1).map fun i => clauseData (linearContext x,selectedData x.1.1.1,i)
set_option maxHeartbeats 8000000 in
def localFactors_numbered : PolyTWitness localFactors := by
  unfold localFactors
  let hctx := PolyTWitness.comp linearContext_numbered (PolyTWitness.id'.fst : PolyTWitness (fun x : LocalInput × Nat => x.1))
  let hsel := PolyTWitness.comp selectedData_numbered (PolyTWitness.id'.fst.fst.fst.fst : PolyTWitness (fun x : LocalInput × Nat => x.1.1.1.1))
  exact PolyTWitness.map (f := fun (x : LocalInput) i => clauseData (linearContext x,selectedData x.1.1.1,i))
    (PolyTWitness.comp clauseData_numbered (PolyTWitness.prodMk hctx (PolyTWitness.prodMk hsel PolyTWitness.id'.snd))) (PolyTWitness.comp (g := fun x : LocalInput => x.1) rowData_numbered PolyTWitness.id'.fst)

def remoteFactorsData (x : LocalInput) : List TableData :=
  (remoteData x.1).map fun e => linearData (linearContext x,true,e.1)
set_option maxHeartbeats 8000000 in
def remoteFactorsData_numbered : PolyTWitness remoteFactorsData := by
  let R := LinearData × Selected
  let E := IncidenceData × Bool
  let h : PolyTWitness (fun p : R => p.2.map fun e => linearData (p.1,true,e.1)) :=
    PolyTWitness.map (f:=fun (p : R) (e : E) => linearData (p.1,true,e.1))
      (PolyTWitness.comp (g:=fun p : R × E => (p.1.1,true,p.2.1)) linearData_numbered
        (PolyTWitness.prodMk PolyTWitness.id'.fst.fst (PolyTWitness.prodMk (PolyTWitness.const true) PolyTWitness.id'.snd.fst))) PolyTWitness.id'.snd
  let hr : PolyTWitness (fun x : LocalInput => remoteData x.1) := PolyTWitness.comp remoteData_numbered PolyTWitness.id'.fst
  exact PolyTWitness.comp (g:=fun x : LocalInput => (linearContext x,remoteData x.1)) h (PolyTWitness.prodMk linearContext_numbered hr)

def assignmentResult (p : LocalInput × TableData) : TableData :=
  bif checks (checkInput p.1) then PolyTContractionTable.add p.2
    (productData ((linearContext p.1).1,localFactors p.1 ++ remoteFactorsData p.1)) else p.2
set_option maxHeartbeats 8000000 in
def assignmentResult_numbered : PolyTWitness assignmentResult := by
  let hc := PolyTWitness.comp checks_numbered checkInput_numbered
  let hf := PolyTWitness.append localFactors_numbered remoteFactorsData_numbered
  let hp : PolyTWitness (fun x : LocalInput => productData ((linearContext x).1,localFactors x ++ remoteFactorsData x)) :=
    PolyTWitness.comp (g:=fun x : LocalInput => ((linearContext x).1,localFactors x ++ remoteFactorsData x)) productData_numbered (PolyTWitness.prodMk linearContext_numbered.fst hf)
  exact PolyTWitness.cond' (PolyTWitness.comp (g:=fun p : LocalInput × TableData => p.1) hc PolyTWitness.id'.fst)
    (PolyTWitness.comp addData_numbered (PolyTWitness.prodMk PolyTWitness.id'.snd (PolyTWitness.comp (g := fun p : LocalInput × TableData => p.1) hp PolyTWitness.id'.fst))) PolyTWitness.id'.snd

set_option maxHeartbeats 400000 in
theorem assignmentResult_eq (x : LocalInput) (acc : TableData) :
    assignmentResult (x,acc) = assignmentStep x.1 acc x.2 := by
  have hcompat := compatible_context x
  have hlocal : localFactors x = (rows x.1).map fun i => clauseWith (tableAlgebra x.1.1) (scheme x.1.1.1)
      (eta x.1.1.1) (axis x.1.1.1) i (selected x.1.1.1) (fun j => assigned (assignmentPairs x,j)) := by
    unfold localFactors
    rw [rowData_eq]
    apply List.map_congr_left
    intro i _
    rw [clauseData_eq _ _ hcompat,selectedData_eq]
    change clauseWith _ _ (etaData x.1.1.1) _ _ _ _ = _
    rw [etaData_eq]
    rfl
  have hremote : remoteFactorsData x = (remotes x.1).map fun e => linearWith (tableAlgebra x.1.1) (scheme x.1.1.1)
      (eta x.1.1.1) (axis x.1.1.1) true e.1 (fun j => assigned (assignmentPairs x,j)) := by
    unfold remoteFactorsData
    rw [← remoteData_eq,List.map_map]
    apply List.map_congr_left
    intro e _
    have h := hcompat.2 e.1
    rw [linearData_eq _ _ _ _ hcompat.1 h.1 h.2.2.2]
    change linearWith _ _ (etaData x.1.1.1) _ _ _ _ = _
    rw [etaData_eq]
    rfl
  unfold assignmentResult assignmentStep clusterStepWith
  dsimp only
  rw [checkInput_eq,hlocal,hremote,productData_eq]
  change (bif _ then _ else _) = (if _ then _ else _)
  -- Both conditions are the same finite assignment observation.
  rw [Bool.cond_eq_ite]
  rfl

set_option maxHeartbeats 400000 in
/-- The actual assignment transition is polynomial-time on all encoded inputs. -/
set_option maxHeartbeats 8000000 in
def assignmentStep_numbered : PolyTWitness (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2) :=
  (PolyTWitness.comp assignmentResult_numbered (PolyTWitness.prodMk (PolyTWitness.prodMk PolyTWitness.id'.fst PolyTWitness.id'.snd.snd) PolyTWitness.id'.snd.fst)).congr
    (fun p => assignmentResult_eq (p.1,p.2.2) p.2.1)

theorem assignmentStep_poly : PolyT (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2) := assignmentStep_numbered.toPolyT

@[instance_reducible] noncomputable def contractionCompiler : IsPolyT PolyTContractionRun.machine := machinePoly assignmentStep_poly
@[instance_reducible] noncomputable def preparedCounterCompiler : IsPolyT (PolyTDenseTraversal.body PolyTContractionRun.machine) := by
  letI := contractionCompiler
  exact PolyTDenseTraversal.bodyIsPolyT PolyTContractionRun.machine

#print axioms assignmentStep_poly
#print axioms assignmentResult_eq
#print axioms contractionCompiler
#print axioms preparedCounterCompiler
end AssignmentTransition

end GIR.Complexity.PolyTAssignmentFactors
