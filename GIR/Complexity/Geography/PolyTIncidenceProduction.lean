import GIR.Complexity.Geography.PolyTOccupiedCopies
import GIR.Complexity.Geography.PolyTRetrievalCoefficient
import ToTuring.Lib.Unary
import GIR.Complexity.Composition.PolyTWitnessDerived

/-! Certify the incidence construction of `prepare`, from the actual
occupied slots, endpoint colors and original clauses. No precomputed
retrieval terms or coefficient values are supplied to the compiler. -/
namespace GIR.Complexity.PolyTIncidenceProduction
open Groundwork GIR.Geography GIR.RobustRetrieval GIR.Algebra GIR.Scheme
open PolyTOccupiedCopies

set_option maxHeartbeats 1000000

attribute [local fun_prop] PolyTRetrievalCoefficient.coefficient_poly copiesData_poly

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
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def zipIdx_numbered {α : Type} [Enc α] : PolyTWitness (fun xs : List α => xs.zipIdx) := zipIdx id'

theorem zipIdx_poly {α : Type} [Enc α] : PolyT (fun xs : List α => xs.zipIdx) := (zipIdx_numbered (α := α)).toPolyT

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def mismatches_numbered : PolyTWitness (fun p : Address × Address => mismatches p.1 p.2) := by
  let h : PolyTWitness (fun p : Address × Address => (p.1.zip p.2).map
      (fun q => if q.1 == q.2 then (0 : Nat) else 1)) :=
    PolyTWitness.map (f := fun (_ : Address × Address) (q : Nat × Nat) => if q.1 == q.2 then 0 else 1)
      (by numbered_fun) (PolyTWitness.zip PolyTWitness.id'.fst PolyTWitness.id'.snd)
  exact h.congr (fun p => by
    exact List.map_zip_eq_zipWith)

theorem mismatches_poly : PolyT (fun p : Address × Address => mismatches p.1 p.2) := mismatches_numbered.toPolyT

def termData (p : TermInput) : Option TermData :=
  let t := p.2.2.2.2
  let c := GIR.Linear.coefficient p.2.2.1 t.2.2.2 p.2.2.2.1
  if c == 0 then none else some (t.1.2,c,mismatches p.1 (p.2.1.getD t.1.2 []))

attribute [local fun_prop] mismatches_poly

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def termData_numbered : PolyTWitness termData := by
  let hc : PolyTWitness (fun p : TermInput => GIR.Linear.coefficient p.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.1) :=
    PolyTWitness.comp (g := fun p : TermInput => (p.2.2.1,p.2.2.2.2.2.2.2,p.2.2.2.1))
      PolyTRetrievalCoefficient.coefficient_numbered (by numbered_fun)
  let hm : PolyTWitness (fun p : TermInput => mismatches p.1 (p.2.1.getD p.2.2.2.2.1.2 [])) :=
    PolyTWitness.comp (g := fun p : TermInput => (p.1,p.2.1.getD p.2.2.2.2.1.2 []))
      mismatches_numbered (by numbered_fun)
  let hsome : PolyTWitness (fun p : TermInput => some (p.2.2.2.2.1.2,
      GIR.Linear.coefficient p.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.1,
      mismatches p.1 (p.2.1.getD p.2.2.2.2.1.2 []))) :=
    PolyTWitness.some' (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk hc hm))
  exact (PolyTWitness.cond' (PolyTWitness.beq' hc (PolyTWitness.const 0)) (PolyTWitness.const none) hsome).congr
    (fun p => by
      unfold termData; dsimp only
      cases GIR.Linear.coefficient p.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.1 == 0 <;> simp)

theorem termData_poly : PolyT termData := termData_numbered.toPolyT

def rowTerms (p : RowInput) : List TermData :=
  p.2.1.filterMap fun t => termData (p.1.2.1.getD p.2.2.2.1.1 [],p.1.1,p.2.2.2.2.2.2,p.1.2.2.2,t)

attribute [local fun_prop] termData_poly

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def rowTerms_numbered : PolyTWitness rowTerms := by
  unfold rowTerms
  exact PolyTWitness.filterMap (f := fun (p : RowInput) (t : SlotData) => termData (p.1.2.1.getD p.2.2.2.1.1 [],p.1.1,p.2.2.2.2.2.2,p.1.2.2.2,t))
    (PolyTWitness.comp (g := fun q : RowInput × SlotData =>
      (q.1.1.2.1.getD q.1.2.2.2.1.1 [],q.1.1.1,q.1.2.2.2.2.2.2,q.1.1.2.2.2,q.2))
      termData_numbered (by numbered_fun)) PolyTWitness.id'.snd.fst

theorem rowTerms_poly : PolyT rowTerms := rowTerms_numbered.toPolyT

def rowPositive (p : RowInput) : Bool :=
  (((p.1.2.2.1.getD p.2.2.2.1.1 []).find? (fun l => l.1 == p.2.2.2.1.2)).map Prod.snd).getD false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def rowPositive_numbered : PolyTWitness rowPositive := by
  unfold rowPositive
  let h : PolyTWitness (fun p : RowInput => (p.1.2.2.1.getD p.2.2.2.1.1 []).find? (fun l => l.1 == p.2.2.2.1.2)) :=
    PolyTWitness.find? (f := fun (p : RowInput) (l : GIR.CNF.Literal) => l.1 == p.2.2.2.1.2) (by numbered_fun) (by numbered_fun)
  exact PolyTWitness.optionGetD (PolyTWitness.optionMap (f := fun (_ : RowInput) (l : GIR.CNF.Literal) => l.2) (by numbered_fun) h) (PolyTWitness.const false)

theorem rowPositive_poly : PolyT rowPositive := rowPositive_numbered.toPolyT

def rowData (p : RowInput) : IncidenceData :=
  (p.2.2.2.1,p.2.2.1,p.2.2.2.2.2.2,rowPositive p,rowTerms p)

attribute [local fun_prop] rowPositive_poly rowTerms_poly

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def rowData_numbered : PolyTWitness rowData := by
  unfold rowData
  exact PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (by numbered_fun)
    (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk rowPositive_numbered rowTerms_numbered)))

theorem rowData_poly : PolyT rowData := rowData_numbered.toPolyT

def blockData (p : BlockInput) : List IncidenceData :=
  p.2.1.map fun s => rowData (p.1,p.2.1,p.2.2,s)

attribute [local fun_prop] rowData_poly

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def blockData_numbered : PolyTWitness blockData := by
  unfold blockData
  exact PolyTWitness.map (f := fun (p : BlockInput) (s : SlotData) => rowData (p.1,p.2.1,p.2.2,s))
    (PolyTWitness.comp (g := fun q : BlockInput × SlotData => (q.1.1,q.1.2.1,q.1.2.2,q.2)) rowData_numbered (by numbered_fun))
    (by numbered_fun)

theorem blockData_poly : PolyT blockData := blockData_numbered.toPolyT

def incidencesData (p : Input) : List IncidenceData :=
  (copiesData p.2).zipIdx.flatMap fun b => blockData (p.1,b)

attribute [local fun_prop] blockData_poly zipIdx_poly

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def incidencesData_numbered : PolyTWitness incidencesData := by
  unfold incidencesData
  exact PolyTWitness.flatMap (f := fun (p : Input) (b : List SlotData × Nat) => blockData (p.1,b))
    (PolyTWitness.comp (g := fun q : Input × (List SlotData × Nat) => (q.1.1,q.2)) blockData_numbered (by numbered_fun))
    (PolyTWitness.comp zipIdx_numbered (PolyTWitness.comp copiesData_numbered PolyTWitness.id'.snd))

theorem incidencesData_poly : PolyT incidencesData := incidencesData_numbered.toPolyT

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
