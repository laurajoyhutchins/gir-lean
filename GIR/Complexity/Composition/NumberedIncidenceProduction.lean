import GIR.Complexity.Geography.PolyTIncidenceProduction
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedRetrievalCoefficient

/-! Data-valued ports of the existing certified operations. Original algorithm and resource proofs are retained. -/
namespace GIR.Complexity.PolyTIncidenceProduction
open Groundwork GIR.Geography GIR.RobustRetrieval GIR.Algebra GIR.Scheme
open PolyTOccupiedCopies
open NumberedPolyTWitness

def zipIdx_numbered {α : Type} [Enc α] : NumberedPolyTWitness (fun xs : List α => xs.zipIdx) := zipIdx id'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def mismatches_numbered : NumberedPolyTWitness (fun p : Address × Address => mismatches p.1 p.2) := by
  let h : NumberedPolyTWitness (fun p : Address × Address => (p.1.zip p.2).map
      (fun q => if q.1 == q.2 then (0 : Nat) else 1)) :=
    NumberedPolyTWitness.map (f := fun (_ : Address × Address) (q : Nat × Nat) => if q.1 == q.2 then 0 else 1)
      (by numbered_fun) (NumberedPolyTWitness.zip NumberedPolyTWitness.id'.fst NumberedPolyTWitness.id'.snd)
  exact h.congr (fun p => by
    exact List.map_zip_eq_zipWith)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def termData_numbered : NumberedPolyTWitness termData := by
  let hc : NumberedPolyTWitness (fun p : TermInput => GIR.Linear.coefficient p.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.1) :=
    NumberedPolyTWitness.comp (g := fun p : TermInput => (p.2.2.1,p.2.2.2.2.2.2.2,p.2.2.2.1))
      PolyTRetrievalCoefficient.coefficient_numbered (by numbered_fun)
  let hm : NumberedPolyTWitness (fun p : TermInput => mismatches p.1 (p.2.1.getD p.2.2.2.2.1.2 [])) :=
    NumberedPolyTWitness.comp (g := fun p : TermInput => (p.1,p.2.1.getD p.2.2.2.2.1.2 []))
      mismatches_numbered (by numbered_fun)
  let hsome : NumberedPolyTWitness (fun p : TermInput => some (p.2.2.2.2.1.2,
      GIR.Linear.coefficient p.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.1,
      mismatches p.1 (p.2.1.getD p.2.2.2.2.1.2 []))) :=
    NumberedPolyTWitness.some' (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk hc hm))
  exact (NumberedPolyTWitness.cond' (NumberedPolyTWitness.beq' hc (NumberedPolyTWitness.const 0)) (NumberedPolyTWitness.const none) hsome).congr
    (fun p => by
      unfold termData; dsimp only
      cases h : GIR.Linear.coefficient p.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.1 == 0 <;> simp [h])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def rowTerms_numbered : NumberedPolyTWitness rowTerms := by
  unfold rowTerms
  exact NumberedPolyTWitness.filterMap (f := fun (p : RowInput) (t : SlotData) => termData (p.1.2.1.getD p.2.2.2.1.1 [],p.1.1,p.2.2.2.2.2.2,p.1.2.2.2,t))
    (NumberedPolyTWitness.comp (g := fun q : RowInput × SlotData =>
      (q.1.1.2.1.getD q.1.2.2.2.1.1 [],q.1.1.1,q.1.2.2.2.2.2.2,q.1.1.2.2.2,q.2))
      termData_numbered (by numbered_fun)) NumberedPolyTWitness.id'.snd.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def rowPositive_numbered : NumberedPolyTWitness rowPositive := by
  unfold rowPositive
  let h : NumberedPolyTWitness (fun p : RowInput => (p.1.2.2.1.getD p.2.2.2.1.1 []).find? (fun l => l.1 == p.2.2.2.1.2)) :=
    NumberedPolyTWitness.find? (f := fun (p : RowInput) (l : GIR.CNF.Literal) => l.1 == p.2.2.2.1.2) (by numbered_fun) (by numbered_fun)
  exact NumberedPolyTWitness.optionGetD (NumberedPolyTWitness.optionMap (f := fun (_ : RowInput) (l : GIR.CNF.Literal) => l.2) (by numbered_fun) h) (NumberedPolyTWitness.const false)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def rowData_numbered : NumberedPolyTWitness rowData := by
  unfold rowData
  exact NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk (by numbered_fun)
    (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk rowPositive_numbered rowTerms_numbered)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def blockData_numbered : NumberedPolyTWitness blockData := by
  unfold blockData
  exact NumberedPolyTWitness.map (f := fun (p : BlockInput) (s : SlotData) => rowData (p.1,p.2.1,p.2.2,s))
    (NumberedPolyTWitness.comp (g := fun q : BlockInput × SlotData => (q.1.1,q.1.2.1,q.1.2.2,q.2)) rowData_numbered (by numbered_fun))
    (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
/-- Retain the numbered witness of the actual first-occurrence grouping.
The key order and filter are identical to copiesData_poly. -/
def copiesData_numbered : NumberedPolyTWitness copiesData := by
  let hk : NumberedPolyTWitness dataKey := by unfold dataKey; numbered_fun
  let hm : NumberedPolyTWitness (fun ss : List SlotData => ss.map dataKey) :=
    NumberedPolyTWitness.map (f := fun (_ : List SlotData) s => dataKey s)
      (NumberedPolyTWitness.comp hk NumberedPolyTWitness.id'.snd) NumberedPolyTWitness.id'
  let hd : NumberedPolyTWitness (fun ss : List SlotData => (ss.map dataKey).eraseDups) :=
    NumberedPolyTWitness.eraseDups hm
  let ht : NumberedPolyTWitness (fun p : (List SlotData × (Nat × Pair)) × SlotData => dataKey p.2 == p.1.2) :=
    NumberedPolyTWitness.beq' (NumberedPolyTWitness.comp hk NumberedPolyTWitness.id'.snd)
      NumberedPolyTWitness.id'.fst.snd
  let hf : NumberedPolyTWitness (fun p : List SlotData × (Nat × Pair) => p.1.filter (fun s => dataKey s == p.2)) :=
    NumberedPolyTWitness.filter ht NumberedPolyTWitness.id'.fst
  exact NumberedPolyTWitness.map hf hd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def incidencesData_numbered : NumberedPolyTWitness incidencesData := by
  unfold incidencesData
  exact NumberedPolyTWitness.flatMap (f := fun (p : Input) (b : List SlotData × Nat) => blockData (p.1,b))
    (NumberedPolyTWitness.comp (g := fun q : Input × (List SlotData × Nat) => (q.1.1,q.2)) blockData_numbered (by numbered_fun))
    (NumberedPolyTWitness.comp zipIdx_numbered (NumberedPolyTWitness.comp copiesData_numbered NumberedPolyTWitness.id'.snd))

end GIR.Complexity.PolyTIncidenceProduction
