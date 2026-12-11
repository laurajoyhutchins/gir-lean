import GIR.Complexity.Geography.PolyTOccupiedCopies
import GIR.Complexity.Geography.PolyTRetrievalCoefficient
import ToTuring.Lib.Unary

/-! Certify the incidence construction of `prepare`, from the actual
occupied slots, endpoint colors and original clauses. No precomputed
retrieval terms or coefficient values are supplied to the compiler. -/
namespace GIR.Complexity.PolyTIncidenceProduction
open Groundwork GIR.Geography GIR.RobustRetrieval GIR.Algebra GIR.Scheme
open PolyTOccupiedCopies

set_option maxHeartbeats 1000000

abbrev TermData := Nat × Int × Exponent
abbrev IncidenceData := Edge × Nat × Mask × Bool × List TermData
abbrev Context := List Address × List Address × GIR.CNF.Formula × Nat
abbrev TermInput := Address × List Address × Mask × Nat × SlotData
abbrev RowInput := Context × List SlotData × Nat × SlotData
abbrev BlockInput := Context × (List SlotData × Nat)
abbrev Input := Context × List SlotData

def encodeTerm (t : LinearTerm) : TermData := (t.varId,t.coefficient,t.degree)
def encodeIncidence (i : Incidence) : IncidenceData :=
  (i.edge,i.copy,i.mask,i.positive,i.terms.map encodeTerm)

/-- `zipIdx` has a polynomial certificate because the index range is
bounded by the length of the actual encoded list. -/
theorem zipIdx_poly {α : Type} [Enc α] : PolyT (fun xs : List α => xs.zipIdx) := by
  have hr : PolyT (fun xs : List α => List.range xs.length) :=
    PolyT.range (Unary.of_length PolyT.id')
  exact (PolyT.zip PolyT.id' hr).congr (fun xs => by
    rw [List.zipIdx_eq_zip_range', List.range_eq_range'])

theorem mismatches_poly : PolyT (fun p : Address × Address => mismatches p.1 p.2) := by
  have h : PolyT (fun p : Address × Address => (p.1.zip p.2).map
      (fun q => if q.1 == q.2 then (0 : Nat) else 1)) :=
    PolyT.map (f := fun (_ : Address × Address) (q : Nat × Nat) => if q.1 == q.2 then 0 else 1)
      (by fun_prop) (PolyT.zip PolyT.id'.fst PolyT.id'.snd)
  exact h.congr (fun p => by
    exact List.map_zip_eq_zipWith)

def termData (p : TermInput) : Option TermData :=
  let t := p.2.2.2.2
  let c := GIR.Linear.coefficient p.2.2.1 t.2.2.2 p.2.2.2.1
  if c == 0 then none else some (t.1.2,c,mismatches p.1 (p.2.1.getD t.1.2 []))

theorem termData_poly : PolyT termData := by
  have hc : PolyT (fun p : TermInput => GIR.Linear.coefficient p.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.1) :=
    PolyT.comp (g := fun p : TermInput => (p.2.2.1,p.2.2.2.2.2.2.2,p.2.2.2.1))
      PolyTRetrievalCoefficient.coefficient_poly (by fun_prop)
  have hm : PolyT (fun p : TermInput => mismatches p.1 (p.2.1.getD p.2.2.2.2.1.2 [])) :=
    PolyT.comp (g := fun p : TermInput => (p.1,p.2.1.getD p.2.2.2.2.1.2 []))
      mismatches_poly (by fun_prop)
  have hsome : PolyT (fun p : TermInput => some (p.2.2.2.2.1.2,
      GIR.Linear.coefficient p.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.1,
      mismatches p.1 (p.2.1.getD p.2.2.2.2.1.2 []))) :=
    PolyT.some' (PolyT.prodMk (by fun_prop) (PolyT.prodMk hc hm))
  exact (PolyT.cond' (PolyT.beq' hc (PolyT.const 0)) (PolyT.const none) hsome).congr
    (fun p => by
      unfold termData; dsimp only
      cases h : GIR.Linear.coefficient p.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.1 == 0 <;> simp [h])

def rowTerms (p : RowInput) : List TermData :=
  p.2.1.filterMap fun t => termData (p.1.2.1.getD p.2.2.2.1.1 [],p.1.1,p.2.2.2.2.2.2,p.1.2.2.2,t)

theorem rowTerms_poly : PolyT rowTerms := by
  unfold rowTerms
  exact PolyT.filterMap (f := fun (p : RowInput) (t : SlotData) => termData (p.1.2.1.getD p.2.2.2.1.1 [],p.1.1,p.2.2.2.2.2.2,p.1.2.2.2,t))
    (PolyT.comp (g := fun q : RowInput × SlotData =>
      (q.1.1.2.1.getD q.1.2.2.2.1.1 [],q.1.1.1,q.1.2.2.2.2.2.2,q.1.1.2.2.2,q.2))
      termData_poly (by fun_prop)) PolyT.id'.snd.fst

def rowPositive (p : RowInput) : Bool :=
  (((p.1.2.2.1.getD p.2.2.2.1.1 []).find? (fun l => l.1 == p.2.2.2.1.2)).map Prod.snd).getD false

theorem rowPositive_poly : PolyT rowPositive := by
  unfold rowPositive
  have h : PolyT (fun p : RowInput => (p.1.2.2.1.getD p.2.2.2.1.1 []).find? (fun l => l.1 == p.2.2.2.1.2)) :=
    PolyT.find? (f := fun (p : RowInput) (l : GIR.CNF.Literal) => l.1 == p.2.2.2.1.2) (by fun_prop) (by fun_prop)
  exact PolyT.optionGetD (PolyT.optionMap (f := fun (_ : RowInput) (l : GIR.CNF.Literal) => l.2) (by fun_prop) h) (PolyT.const false)

def rowData (p : RowInput) : IncidenceData :=
  (p.2.2.2.1,p.2.2.1,p.2.2.2.2.2.2,rowPositive p,rowTerms p)

theorem rowData_poly : PolyT rowData := by
  unfold rowData
  exact PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop)
    (PolyT.prodMk (by fun_prop) (PolyT.prodMk rowPositive_poly rowTerms_poly)))

def blockData (p : BlockInput) : List IncidenceData :=
  p.2.1.map fun s => rowData (p.1,p.2.1,p.2.2,s)

theorem blockData_poly : PolyT blockData := by
  unfold blockData
  exact PolyT.map (f := fun (p : BlockInput) (s : SlotData) => rowData (p.1,p.2.1,p.2.2,s))
    (PolyT.comp (g := fun q : BlockInput × SlotData => (q.1.1,q.1.2.1,q.1.2.2,q.2)) rowData_poly (by fun_prop))
    (by fun_prop)

def incidencesData (p : Input) : List IncidenceData :=
  (copiesData p.2).zipIdx.flatMap fun b => blockData (p.1,b)

theorem incidencesData_poly : PolyT incidencesData := by
  unfold incidencesData
  exact PolyT.flatMap (f := fun (p : Input) (b : List SlotData × Nat) => blockData (p.1,b))
    (PolyT.comp (g := fun q : Input × (List SlotData × Nat) => (q.1.1,q.2)) blockData_poly (by fun_prop))
    (PolyT.comp zipIdx_poly (PolyT.comp copiesData_poly PolyT.id'.snd))

/-- Exact term sequence, including zero exclusion and repeated variable occurrences. -/
theorem rowTerms_eq (p : Placement) (d : Nat) (f : GIR.CNF.Formula)
    (b : List Slot) (i : Nat) (s : Slot) :
    rowTerms ((p.variables,p.predicates,f,d),b.map encodeSlot,i,encodeSlot s) =
      (b.filterMap fun t =>
        let c := GIR.Linear.coefficient s.mask t.mask d
        if c == 0 then none else some (⟨t.edge.2,c,mismatches p.predicates[s.edge.1]! p.variables[t.edge.2]!⟩ : LinearTerm)).map encodeTerm := by
  unfold rowTerms
  rw [List.filterMap_map,List.map_filterMap]
  apply congrArg (fun g => b.filterMap g)
  funext t
  simp only [Function.comp_def, termData, encodeSlot, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases h : GIR.Linear.coefficient s.mask t.mask d == 0 <;> simp [h,encodeTerm,show (default : Address) = [] from rfl]

theorem rowData_eq (p : Placement) (d : Nat) (f : GIR.CNF.Formula)
    (b : List Slot) (i : Nat) (s : Slot) :
    rowData ((p.variables,p.predicates,f,d),b.map encodeSlot,i,encodeSlot s) =
      encodeIncidence ⟨s.edge,i,s.mask,((f[s.edge.1]!).find? (fun l => l.1 == s.edge.2) |>.map Prod.snd).getD false,
        b.filterMap fun t =>
          let c := GIR.Linear.coefficient s.mask t.mask d
          if c == 0 then none else some ⟨t.edge.2,c,mismatches p.predicates[s.edge.1]! p.variables[t.edge.2]!⟩⟩ := by
  unfold rowData encodeIncidence
  rw [rowTerms_eq]
  simp [rowPositive,encodeSlot,List.getElem!_eq_getElem?_getD,List.getD_eq_getElem?_getD,show (default : List GIR.CNF.Literal) = [] from rfl]

private theorem map_zipIdx {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    (xs.map f).zipIdx i = (xs.zipIdx i).map (fun a => (f a.1,a.2)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih => simp [ih]

/-- The entire produced incidence list is exactly the field used by `prepare`. -/
theorem prepare_incidences_eq (p : Placement) (d : Nat) (f : GIR.CNF.Formula) :
    incidencesData ((p.variables,p.predicates,f,d),p.slots.map encodeSlot) =
      (prepare p d f).incidences.map encodeIncidence := by
  unfold incidencesData prepare
  dsimp only
  rw [copiesData_eq, map_zipIdx, List.flatMap_map, List.map_flatMap]
  apply congrArg (fun g => (copies p).zipIdx.flatMap g)
  funext a
  unfold blockData
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro s hs
  exact rowData_eq p d f a.1 a.2 s

#print axioms zipIdx_poly
#print axioms mismatches_poly
#print axioms termData_poly
#print axioms rowData_poly
#print axioms incidencesData_poly
#print axioms rowTerms_eq
#print axioms prepare_incidences_eq
end GIR.Complexity.PolyTIncidenceProduction
