import GIR.Complexity.Composition.PolyTAssignmentFactors

/-! Compile the actual marked clause and remote factors. -/
namespace GIR.Complexity.PolyTAssignmentFactors
open Groundwork GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTContractionRun PolyTContractionTable PolyTIncidenceProduction PolyTOccupiedCopies
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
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

theorem clauseIncidences_poly : PolyT clauseIncidences := by
  unfold clauseIncidences
  exact PolyT.filter (f := fun (p : ClauseInput) (e : IncidenceData × Bool) => e.1.1.1 == p.2.2)
    (PolyT.beq' PolyT.id'.snd.fst.fst.fst PolyT.id'.fst.snd.snd) PolyT.id'.snd.fst

def clauseData (p : ClauseInput) : TableData :=
  let ins := clauseIncidences p
  let v := PolyTContractionTable.neg (productData (p.1.1,ins.map fun e => factorData (p.1,e)))
  bif ins.any Prod.snd then v else PolyTContractionTable.add (scalarData (p.1.1,1)) v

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
end GIR.Complexity.PolyTAssignmentFactors
