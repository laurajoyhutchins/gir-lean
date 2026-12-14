import GIR.Complexity.Geography.PolyTIncidenceProduction
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Composition.NumberedRetrievalCoefficient

/-! Data-valued ports of the existing certified operations. Original algorithm and resource proofs are retained. -/
namespace GIR.Complexity.PolyTIncidenceProduction
open Groundwork GIR.Geography GIR.RobustRetrieval GIR.Algebra GIR.Scheme
open PolyTOccupiedCopies
open PolyTWitness

def zipIdx_numbered {α : Type} [Enc α] : PolyTWitness (fun xs : List α => xs.zipIdx) := zipIdx id'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def mismatches_numbered : PolyTWitness (fun p : Address × Address => mismatches p.1 p.2) := by
  let h : PolyTWitness (fun p : Address × Address => (p.1.zip p.2).map
      (fun q => if q.1 == q.2 then (0 : Nat) else 1)) :=
    PolyTWitness.map (f := fun (_ : Address × Address) (q : Nat × Nat) => if q.1 == q.2 then 0 else 1)
      (by numbered_fun) (PolyTWitness.zip PolyTWitness.id'.fst PolyTWitness.id'.snd)
  exact h.congr (fun p => by
    exact List.map_zip_eq_zipWith)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def rowTerms_numbered : PolyTWitness rowTerms := by
  unfold rowTerms
  exact PolyTWitness.filterMap (f := fun (p : RowInput) (t : SlotData) => termData (p.1.2.1.getD p.2.2.2.1.1 [],p.1.1,p.2.2.2.2.2.2,p.1.2.2.2,t))
    (PolyTWitness.comp (g := fun q : RowInput × SlotData =>
      (q.1.1.2.1.getD q.1.2.2.2.1.1 [],q.1.1.1,q.1.2.2.2.2.2.2,q.1.1.2.2.2,q.2))
      termData_numbered (by numbered_fun)) PolyTWitness.id'.snd.fst

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def rowPositive_numbered : PolyTWitness rowPositive := by
  unfold rowPositive
  let h : PolyTWitness (fun p : RowInput => (p.1.2.2.1.getD p.2.2.2.1.1 []).find? (fun l => l.1 == p.2.2.2.1.2)) :=
    PolyTWitness.find? (f := fun (p : RowInput) (l : GIR.CNF.Literal) => l.1 == p.2.2.2.1.2) (by numbered_fun) (by numbered_fun)
  exact PolyTWitness.optionGetD (PolyTWitness.optionMap (f := fun (_ : RowInput) (l : GIR.CNF.Literal) => l.2) (by numbered_fun) h) (PolyTWitness.const false)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def rowData_numbered : PolyTWitness rowData := by
  unfold rowData
  exact PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (by numbered_fun)
    (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk rowPositive_numbered rowTerms_numbered)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def blockData_numbered : PolyTWitness blockData := by
  unfold blockData
  exact PolyTWitness.map (f := fun (p : BlockInput) (s : SlotData) => rowData (p.1,p.2.1,p.2.2,s))
    (PolyTWitness.comp (g := fun q : BlockInput × SlotData => (q.1.1,q.1.2.1,q.1.2.2,q.2)) rowData_numbered (by numbered_fun))
    (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
/-- Retain the numbered witness of the actual first-occurrence grouping.
The key order and filter are identical to copiesData_poly. -/
def copiesData_numbered : PolyTWitness copiesData := by
  let hk : PolyTWitness dataKey := by unfold dataKey; numbered_fun
  let hm : PolyTWitness (fun ss : List SlotData => ss.map dataKey) :=
    PolyTWitness.map (f := fun (_ : List SlotData) s => dataKey s)
      (PolyTWitness.comp hk PolyTWitness.id'.snd) PolyTWitness.id'
  let hd : PolyTWitness (fun ss : List SlotData => (ss.map dataKey).eraseDups) :=
    PolyTWitness.eraseDups hm
  let ht : PolyTWitness (fun p : (List SlotData × (Nat × Pair)) × SlotData => dataKey p.2 == p.1.2) :=
    PolyTWitness.beq' (PolyTWitness.comp hk PolyTWitness.id'.snd)
      PolyTWitness.id'.fst.snd
  let hf : PolyTWitness (fun p : List SlotData × (Nat × Pair) => p.1.filter (fun s => dataKey s == p.2)) :=
    PolyTWitness.filter ht PolyTWitness.id'.fst
  exact PolyTWitness.map hf hd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def incidencesData_numbered : PolyTWitness incidencesData := by
  unfold incidencesData
  exact PolyTWitness.flatMap (f := fun (p : Input) (b : List SlotData × Nat) => blockData (p.1,b))
    (PolyTWitness.comp (g := fun q : Input × (List SlotData × Nat) => (q.1.1,q.2)) blockData_numbered (by numbered_fun))
    (PolyTWitness.comp zipIdx_numbered (PolyTWitness.comp copiesData_numbered PolyTWitness.id'.snd))

end GIR.Complexity.PolyTIncidenceProduction
