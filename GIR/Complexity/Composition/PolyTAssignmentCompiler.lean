import GIR.Complexity.Composition.PolyTContractionCompiler
import GIR.Complexity.Polynomial.PolyTDenseProduct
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

set_option maxHeartbeats 300000 in
theorem factorData_poly : PolyT factorData := by
  have a : PolyT (fun p : FactorInput => p.1.1) := PolyT.id'.fst.fst
  have positive : PolyT (fun p : FactorInput => p.2.1.2.2.2.1) := PolyT.id'.snd.fst.snd.snd.snd.fst
  have h₁ : PolyT (fun p : FactorInput => scalarData (p.1.1,bif p.2.1.2.2.2.1 then -1 else 1)) :=
    PolyT.comp scalarData_poly (PolyT.prodMk a (PolyT.cond' positive (PolyT.const (-1:Int)) (PolyT.const 1)))
  have h₂ : PolyT (fun p : FactorInput => linearData (p.1,false,p.2.1)) :=
    PolyT.comp linearData_poly (PolyT.prodMk PolyT.id'.fst (PolyT.prodMk (PolyT.const false) PolyT.id'.snd.fst))
  have h₃ : PolyT (fun p : FactorInput => scalarData (p.1.1,1)) :=
    PolyT.comp scalarData_poly (PolyT.prodMk a (PolyT.const 1))
  have h₄ := PolyT.comp addData_poly (PolyT.prodMk h₃ (PolyT.comp negData_poly h₂))
  exact PolyT.cond' PolyT.id'.snd.snd h₁ (PolyT.cond' positive h₄ h₂)

def clauseIncidences (p : ClauseInput) : Selected := p.2.1.filter fun e => e.1.1.1 == p.2.2

set_option maxHeartbeats 300000 in
theorem clauseIncidences_poly : PolyT clauseIncidences := by
  unfold clauseIncidences
  exact PolyT.filter (f := fun (p : ClauseInput) (e : IncidenceData × Bool) => e.1.1.1 == p.2.2)
    (PolyT.beq' PolyT.id'.snd.fst.fst.fst PolyT.id'.fst.snd.snd) PolyT.id'.snd.fst

def clauseData (p : ClauseInput) : TableData :=
  let ins := clauseIncidences p
  let v := PolyTContractionTable.neg (productData (p.1.1,ins.map fun e => factorData (p.1,e)))
  bif ins.any Prod.snd then v else PolyTContractionTable.add (scalarData (p.1.1,1)) v

set_option maxHeartbeats 300000 in
theorem clauseData_poly : PolyT clauseData := by
  have h₁ : PolyT (fun p : ClauseInput => (clauseIncidences p).map fun e => factorData (p.1,e)) :=
    PolyT.map (f := fun (p : ClauseInput) e => factorData (p.1,e))
      (PolyT.comp factorData_poly (PolyT.prodMk PolyT.id'.fst.fst PolyT.id'.snd)) clauseIncidences_poly
  have h₂ := PolyT.comp negData_poly (PolyT.comp productData_poly (PolyT.prodMk (PolyT.id'.fst.fst : PolyT (fun p : ClauseInput => p.1.1)) h₁))
  have h₃ := PolyT.comp scalarData_poly (PolyT.prodMk (PolyT.id'.fst.fst : PolyT (fun p : ClauseInput => p.1.1)) (PolyT.const 1))
  have h₄ := PolyT.comp addData_poly (PolyT.prodMk h₃ h₂)
  exact PolyT.cond' (PolyT.any (f:=fun (_ : ClauseInput) e => e.2) PolyT.id'.snd.snd clauseIncidences_poly) h₂ h₄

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

set_option maxHeartbeats 300000 in
theorem fullBits_poly : PolyT fullBits := by
  unfold fullBits
  exact PolyT.map (f := fun (p : FullBitsInput) j => assigned (p.2,j))
    (PolyT.comp assigned_poly (PolyT.prodMk PolyT.id'.fst.snd PolyT.id'.snd))
    (PolyT.range (Unary.of_length PolyT.id'.fst))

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

set_option maxHeartbeats 300000 in
theorem vectorFor_poly : PolyT vectorFor := by
  unfold vectorFor
  have hs : PolyT (fun p : VectorQuery => p.2.2.map fun s => (s.2.2.2,s.1.2)) :=
    PolyT.map (f:=fun (_ : VectorQuery) (s : SlotData) => (s.2.2.2,s.1.2)) (by fun_prop) PolyT.id'.snd.snd
  exact PolyT.comp PolyTHintVector.vector_poly
    (PolyT.prodMk PolyT.id'.fst.fst (PolyT.prodMk PolyT.id'.fst.snd.snd.snd.fst
      (PolyT.prodMk PolyT.id'.snd.fst (PolyT.prodMk PolyT.id'.fst.snd.snd.snd.snd.snd hs))))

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

set_option maxHeartbeats 300000 in
theorem blockHeadCheck_poly : PolyT blockHeadCheck := by
  let C := BlockHeadInput
  have a : PolyT (fun p : C => p.1.1.2.2.2.1) := PolyT.id'.fst.fst.snd.snd.snd.fst
  have color : PolyT (fun p : C => p.1.1.2.2.2.2.1) := PolyT.id'.fst.fst.snd.snd.snd.snd.fst
  have l := PolyT.getD (PolyT.id'.snd.snd.snd.fst.fst : PolyT (fun p : C => p.2.2.2.1.1)) a (PolyT.const 0)
  have r := PolyT.getD (PolyT.id'.snd.snd.snd.fst.snd : PolyT (fun p : C => p.2.2.2.1.2)) a (PolyT.const 0)
  have eta := PolyT.getD (PolyT.id'.fst.fst.snd.fst : PolyT (fun p : C => p.1.1.2.1)) PolyT.id'.fst.snd.snd (PolyT.const [])
  have gamma := PolyT.getD (PolyT.id'.fst.fst.snd.snd.fst : PolyT (fun p : C => p.1.1.2.2.1)) PolyT.id'.fst.snd.snd (PolyT.const [])
  have v (b : Bool) : PolyT (fun p : C => vectorFor (p.1.1,b,p.1.2.1)) :=
    PolyT.comp vectorFor_poly (PolyT.prodMk PolyT.id'.fst.fst (PolyT.prodMk (PolyT.const b) PolyT.id'.fst.snd.fst))
  have h := PolyT.comp addData_poly (PolyT.prodMk gamma (v true))
  exact PolyT.and' (PolyT.or' (PolyT.not' (PolyT.beq' color l)) (PolyT.beq' (v false) gamma))
    (PolyT.or' (PolyT.not' (PolyT.beq' color r)) (PolyT.beq' h eta))

def blockCheck (p : BlockInput) : Bool := p.2.1.head?.elim true (fun s => blockHeadCheck (p,s))

set_option maxHeartbeats 300000 in
theorem blockCheck_poly : PolyT blockCheck := by
  unfold blockCheck
  exact PolyT.optionElim (f:=fun (p : BlockInput) s => blockHeadCheck (p,s))
    (PolyT.head? PolyT.id'.snd.fst) (PolyT.const true) blockHeadCheck_poly

abbrev ChecksInput := CheckContext × List (List SlotData)

def checks (p : ChecksInput) : Bool := p.2.zipIdx.all fun b => blockCheck (p.1,b)

set_option maxHeartbeats 300000 in
theorem checks_poly : PolyT checks := by
  unfold checks
  exact PolyT.all (f:=fun (p : ChecksInput) b => blockCheck (p.1,b))
    (PolyT.comp blockCheck_poly (PolyT.prodMk PolyT.id'.fst.fst PolyT.id'.snd))
    (PolyT.comp zipIdx_poly PolyT.id'.snd)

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
set_option maxHeartbeats 400000 in
private theorem data_poly : PolyT data := by unfold data; exact PolyT.id'.fst.fst.fst.fst.fst

def unpackData (p : PreparedData × List Nat) : Hints :=
  unpack p.1.2.1.length p.1.2.2.1.length (p.2.map Int.ofNat)
set_option maxHeartbeats 400000 in
private theorem unpackData_poly : PolyT unpackData := by
  unfold unpackData
  have h : PolyT (fun p : PreparedData × List Nat => p.2.map Int.ofNat) :=
    PolyT.map (f := fun (_ : PreparedData × List Nat) (j : Nat) => Int.ofNat j) (PolyT.natCast (PolyT.id'.snd : PolyT (fun p : (PreparedData × List Nat) × Nat => p.2))) PolyT.id'.snd
  exact PolyT.comp PolyTAdviceUnpack.unpack_from_keys_poly
    (PolyT.prodMk PolyT.id'.fst.snd.fst (PolyT.prodMk PolyT.id'.fst.snd.snd.fst h))

def etaData (x : ContractInput) : Hints := unpackData (data x,x.1.1.1.2)
def gammaData (x : ContractInput) : Hints := unpackData (data x,x.1.2)
set_option maxHeartbeats 400000 in
private theorem etaData_poly : PolyT etaData :=
  PolyT.comp (g := fun x : ContractInput => (data x,x.1.1.1.2)) unpackData_poly (PolyT.prodMk data_poly PolyT.id'.fst.fst.fst.snd)
set_option maxHeartbeats 400000 in
private theorem gammaData_poly : PolyT gammaData :=
  PolyT.comp (g := fun x : ContractInput => (data x,x.1.2)) unpackData_poly (PolyT.prodMk data_poly PolyT.id'.fst.snd)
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
set_option maxHeartbeats 400000 in
private theorem algebraData_poly : PolyT algebraData := by
  unfold algebraData
  have hx : PolyT (fun x : ClusterInput => x.1.1) := PolyT.id'.fst.fst
  have hw := PolyT.mul (PolyT.const 2) (PolyT.comp data_poly hx).fst.snd.fst
  exact PolyT.prodMk (PolyT.comp cap_poly hx) (PolyT.prodMk (PolyT.comp axis_poly hx)
    (PolyT.prodMk hw PolyT.id'.fst.snd))

def assignmentPairs (x : LocalInput) : Assignment := (vars x.1).zip x.2
set_option maxHeartbeats 400000 in
private theorem assignmentPairs_poly : PolyT assignmentPairs :=
  PolyT.zip (PolyT.comp vars_poly PolyT.id'.fst) PolyT.id'.snd

def linearContext (x : LocalInput) : LinearData :=
  (algebraData x.1,(data x.1.1.1).2.1,etaData x.1.1.1,assignmentPairs x)
set_option maxHeartbeats 400000 in
private theorem linearContext_poly : PolyT linearContext := by
  have hx : PolyT (fun x : LocalInput => x.1.1.1) := PolyT.id'.fst.fst.fst
  exact PolyT.prodMk (PolyT.comp algebraData_poly PolyT.id'.fst)
    (PolyT.prodMk (PolyT.comp data_poly hx).snd.fst (PolyT.prodMk (PolyT.comp etaData_poly hx) assignmentPairs_poly))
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
set_option maxHeartbeats 400000 in
private theorem selectedData_poly : PolyT selectedData :=
  PolyT.zip data_poly.snd.snd.snd.fst PolyT.id'.snd
set_option maxHeartbeats 400000 in
private theorem selectedData_eq (x : ContractInput) : (selectedData x).map decodeSelected = selected x := by
  unfold selectedData selected scheme scanView prepared preparedView decodePrepared data
  rw [List.zip_map_left]
  rfl

def predicateData (x : ContractInput) : List Address := (data x).1.2.2.2.1
set_option maxHeartbeats 400000 in
private theorem predicateData_poly : PolyT predicateData := data_poly.fst.snd.snd.snd.fst

def rowData (x : ClusterInput) : List Nat :=
  (List.range (predicateData x.1.1).length).filter fun j =>
    ((predicateData x.1.1).getD j []).getD (axis x.1.1) 0 == x.2
set_option maxHeartbeats 400000 in
private theorem rowData_poly : PolyT rowData := by
  have hp : PolyT (fun x : ClusterInput => predicateData x.1.1) := PolyT.comp predicateData_poly PolyT.id'.fst.fst
  have ha : PolyT (fun x : ClusterInput => axis x.1.1) := PolyT.comp axis_poly PolyT.id'.fst.fst
  exact indicesAt_poly hp ha PolyT.id'.snd
set_option maxHeartbeats 400000 in
private theorem rowData_eq (x : ClusterInput) : rowData x = rows x := by
  unfold rowData rows predicateData data scheme scanView prepared preparedView decodePrepared decodePlacement
  simp only [List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  rfl

def remoteData (x : ClusterInput) : Selected := (selectedData x.1.1).filter fun e =>
  e.2 && ((variableData x.1.1).getD e.1.1.2 []).getD (axis x.1.1) 0 == x.2
set_option maxHeartbeats 400000 in
private theorem remoteData_poly : PolyT remoteData := by
  let R := List Address × Nat × Nat × Selected
  let E := IncidenceData × Bool
  have h : PolyT (fun p : R => p.2.2.2.filter fun e =>
      e.2 && ((p.1.getD e.1.1.2 []).getD p.2.1 0 == p.2.2.1)) := by
    have hv : PolyT (fun p : R × E => (p.1.1.getD p.2.1.1.2 []).getD p.1.2.1 0) :=
      PolyT.getD (PolyT.getD PolyT.id'.fst.fst PolyT.id'.snd.fst.fst.snd (PolyT.const [])) PolyT.id'.fst.snd.fst (PolyT.const 0)
    exact PolyT.filter (f:=fun (p : R) (e : E) => e.2 && ((p.1.getD e.1.1.2 []).getD p.2.1 0 == p.2.2.1))
      (PolyT.and' PolyT.id'.snd.snd (PolyT.beq' hv PolyT.id'.fst.snd.snd.fst)) PolyT.id'.snd.snd.snd
  have hv : PolyT (fun x : ClusterInput => variableData x.1.1) := by unfold variableData; fun_prop
  have ha : PolyT (fun x : ClusterInput => axis x.1.1) := PolyT.comp axis_poly PolyT.id'.fst.fst
  have hs : PolyT (fun x : ClusterInput => selectedData x.1.1) := PolyT.comp selectedData_poly PolyT.id'.fst.fst
  exact PolyT.comp (g:=fun x : ClusterInput => (variableData x.1.1,axis x.1.1,x.2,selectedData x.1.1))
    h (PolyT.prodMk hv (PolyT.prodMk ha (PolyT.prodMk PolyT.id'.snd hs)))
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
set_option maxHeartbeats 400000 in
private theorem checkInput_poly : PolyT checkInput := by
  have hx : PolyT (fun x : LocalInput => x.1.1.1) := PolyT.id'.fst.fst.fst
  have hd := PolyT.comp data_poly hx
  have hv : PolyT (fun x : LocalInput => variableData x.1.1.1) := by unfold variableData; fun_prop
  have hb := PolyT.comp fullBits_poly (PolyT.prodMk hv assignmentPairs_poly)
  exact PolyT.prodMk (PolyT.prodMk hd.snd.fst (PolyT.prodMk (PolyT.comp etaData_poly hx)
    (PolyT.prodMk (PolyT.comp gammaData_poly hx) (PolyT.prodMk (PolyT.comp axis_poly hx)
      (PolyT.prodMk PolyT.id'.fst.snd hb))))) hd.snd.snd.fst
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
set_option maxHeartbeats 400000 in
private theorem localFactors_poly : PolyT localFactors := by
  unfold localFactors
  have hctx := PolyT.comp linearContext_poly (PolyT.id'.fst : PolyT (fun x : LocalInput × Nat => x.1))
  have hsel := PolyT.comp selectedData_poly (PolyT.id'.fst.fst.fst.fst : PolyT (fun x : LocalInput × Nat => x.1.1.1.1))
  exact PolyT.map (f := fun (x : LocalInput) i => clauseData (linearContext x,selectedData x.1.1.1,i))
    (PolyT.comp clauseData_poly (PolyT.prodMk hctx (PolyT.prodMk hsel PolyT.id'.snd))) (PolyT.comp (g := fun x : LocalInput => x.1) rowData_poly PolyT.id'.fst)

def remoteFactorsData (x : LocalInput) : List TableData :=
  (remoteData x.1).map fun e => linearData (linearContext x,true,e.1)
set_option maxHeartbeats 400000 in
private theorem remoteFactorsData_poly : PolyT remoteFactorsData := by
  let R := LinearData × Selected
  let E := IncidenceData × Bool
  have h : PolyT (fun p : R => p.2.map fun e => linearData (p.1,true,e.1)) :=
    PolyT.map (f:=fun (p : R) (e : E) => linearData (p.1,true,e.1))
      (PolyT.comp (g:=fun p : R × E => (p.1.1,true,p.2.1)) linearData_poly
        (PolyT.prodMk PolyT.id'.fst.fst (PolyT.prodMk (PolyT.const true) PolyT.id'.snd.fst))) PolyT.id'.snd
  have hr : PolyT (fun x : LocalInput => remoteData x.1) := PolyT.comp remoteData_poly PolyT.id'.fst
  exact PolyT.comp (g:=fun x : LocalInput => (linearContext x,remoteData x.1)) h (PolyT.prodMk linearContext_poly hr)

def assignmentResult (p : LocalInput × TableData) : TableData :=
  bif checks (checkInput p.1) then PolyTContractionTable.add p.2
    (productData ((linearContext p.1).1,localFactors p.1 ++ remoteFactorsData p.1)) else p.2
set_option maxHeartbeats 400000 in
private theorem assignmentResult_poly : PolyT assignmentResult := by
  have hc := PolyT.comp checks_poly checkInput_poly
  have hf := PolyT.append localFactors_poly remoteFactorsData_poly
  have hp : PolyT (fun x : LocalInput => productData ((linearContext x).1,localFactors x ++ remoteFactorsData x)) :=
    PolyT.comp (g:=fun x : LocalInput => ((linearContext x).1,localFactors x ++ remoteFactorsData x)) productData_poly (PolyT.prodMk linearContext_poly.fst hf)
  exact PolyT.cond' (PolyT.comp (g:=fun p : LocalInput × TableData => p.1) hc PolyT.id'.fst)
    (PolyT.comp addData_poly (PolyT.prodMk PolyT.id'.snd (PolyT.comp (g := fun p : LocalInput × TableData => p.1) hp PolyT.id'.fst))) PolyT.id'.snd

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
theorem assignmentStep_poly : PolyT (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2) :=
  (PolyT.comp assignmentResult_poly (PolyT.prodMk (PolyT.prodMk PolyT.id'.fst PolyT.id'.snd.snd) PolyT.id'.snd.fst)).congr
    (fun p => assignmentResult_eq (p.1,p.2.2) p.2.1)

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
