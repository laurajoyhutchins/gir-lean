import GIR.Complexity.Geography.PolyTPreparationResources
import GIR.SAT.Reduction
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Geography.PolyTSlotAllocation
import GIR.Complexity.Geography.PolyTIncidenceProduction

/-! Runtime occurrence reduction, using the original ambient list and
source-order clause occurrences. No normalization or oracle is performed. -/
namespace GIR.Complexity.PolyTOccurrenceRun
open Groundwork GIR.SAT.Occurrence GIR.CNF
open PolyTScheduledWidth PolyTIncidenceProduction PolyTOccupiedCopies
set_option maxHeartbeats 500000

abbrev Input := Ambient × Formula

/-- The declared dimension before occurrence reduction. -/
abbrev originalVariableCount (x : Input) : Nat := x.1.length
abbrev ReducedData := Ambient × Formula × Nat

def numberRow (p : Nat × List Literal) : List Literal :=
  p.2.zipIdx.map fun (l,j) => (p.1+j,l.2)

def numbered (f : Formula) (i : Nat) : Formula :=
  f.zipIdx.map fun (row,j) => numberRow (i+(f.take j).flatten.length,row)

theorem numbered_eq (f : Formula) (i : Nat) : numbered f i = numberRows f i := by
  induction f generalizing i with
  | nil => rfl
  | cons row rest ih =>
    unfold numbered at *
    rw [List.zipIdx_cons', List.map_cons, List.map_map]
    simp only [List.take_zero,List.flatten_nil,List.length_nil,Nat.add_zero,numberRows,numberRow]
    congr 1
    rw [← ih]
    apply List.map_congr_left
    intro a _
    simp [numberRow,List.take_succ_cons,Nat.add_assoc]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def numberRow_numbered : PolyTWitness numberRow := by
  unfold numberRow
  exact PolyTWitness.map (f := fun (p : Nat × List Literal) (l : Literal × Nat) => (p.1+l.2,l.1.2))
    (by numbered_fun) (PolyTWitness.comp zipIdx_numbered PolyTWitness.id'.snd)

theorem numberRow_poly : PolyT numberRow := numberRow_numbered.toPolyT

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def numbered_numbered : PolyTWitness (fun p : Nat × Formula => numbered p.2 p.1) := by
  unfold numbered
  apply PolyTWitness.map (f := fun (p : Nat × Formula) (r : List Literal × Nat) => numberRow (p.1+(p.2.take r.2).flatten.length,r.1))
  · exact PolyTWitness.comp numberRow_numbered (by numbered_fun)
  · exact PolyTWitness.comp zipIdx_numbered PolyTWitness.id'.snd

theorem numbered_poly : PolyT (fun p : Nat × Formula => numbered p.2 p.1) := numbered_numbered.toPolyT

/-- Exact original implication-cycle order, including zero and singleton. -/
def cycleData (ids : List Nat) : Formula :=
  if ids.length < 2 then [] else
    (ids.zip (ids.tail ++ [ids.headD 0])).map fun (j,k) => [(j,false),(k,true)]

theorem cycleData_eq (ids : List Nat) : cycleData ids = cycle ids := by
  cases ids with
  | nil => rfl
  | cons a ids => cases ids <;> rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def cycleData_numbered : PolyTWitness cycleData := by
  let h : PolyTWitness (fun ids : List Nat =>
      if ids.length < 2 then [] else
        (ids.zip (ids.tail ++ [ids.headD 0])).map
          (fun p : Nat × Nat => [(p.1,false),(p.2,true)])) := by
    numbered_fun
  exact h.congr fun ids => by
    by_cases hs : ids.length < 2
    · simp [cycleData, hs]
    · simp only [cycleData, ite_eq_right hs]

theorem cycleData_poly : PolyT cycleData := cycleData_numbered.toPolyT

def originals (f : Formula) : List Nat := f.flatten.map Prod.fst

def groups (p : Input) : List (List Nat) :=
  (List.range p.1.length).map fun j => ((originals p.2).zipIdx.filter (fun x => x.1 == j)).map Prod.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def originals_numbered : PolyTWitness originals := by unfold originals; numbered_fun

theorem originals_poly : PolyT originals := originals_numbered.toPolyT

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def groups_numbered : PolyTWitness groups := by
  let ho : PolyTWitness (fun p : Input => (originals p.2).zipIdx) :=
    PolyTWitness.comp zipIdx_numbered (PolyTWitness.comp originals_numbered PolyTWitness.id'.snd)
  let hmap : PolyTWitness (fun p : List (Nat × Nat) × Nat => (p.1.filter (fun x => x.1 == p.2)).map Prod.snd) := by numbered_fun
  let hf : PolyTWitness (fun p : Input × Nat => ((originals p.1.2).zipIdx.filter (fun x => x.1 == p.2)).map Prod.snd) :=
    PolyTWitness.comp (g := fun p : Input × Nat => ((originals p.1.2).zipIdx,p.2)) hmap (PolyTWitness.prodMk (PolyTWitness.comp (g := Prod.fst) ho PolyTWitness.id'.fst) PolyTWitness.id'.snd)
  exact PolyTWitness.map hf (PolyTWitness.range (PolyTWitness.unary_of_length PolyTWitness.id'.fst))

theorem groups_poly : PolyT groups := groups_numbered.toPolyT

def reduced (p : Input) : ReducedData :=
  ((originals p.2).map (fun _ => ()),numbered p.2 0 ++ (groups p).flatMap cycleData,
    p.1.length-(originals p.2).eraseDups.length)

theorem reduced_eq (p : Input) : reduced p =
    (List.replicate (reduce p.1.length p.2).n (), (reduce p.1.length p.2).formula,(reduce p.1.length p.2).unused) := by
  unfold reduced reduce groups originals
  simp only [numbered_eq,List.map_const']
  rw [show cycleData = cycle from funext cycleData_eq]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def reduced_numbered : PolyTWitness reduced := by
  let ho : PolyTWitness (fun p : Input => originals p.2) := PolyTWitness.comp originals_numbered PolyTWitness.id'.snd
  let hn : PolyTWitness (fun p : Input => numbered p.2 0) := PolyTWitness.comp (g := fun p : Input => (0,p.2)) numbered_numbered (by numbered_fun)
  let hc : PolyTWitness (fun p : Input => (groups p).flatMap cycleData) :=
    PolyTWitness.flatMap (f := fun (_ : Input) xs => cycleData xs) (PolyTWitness.comp (g := fun p : Input × List Nat => p.2) cycleData_numbered PolyTWitness.id'.snd) groups_numbered
  let ha : PolyTWitness (fun p : Input => (originals p.2).map (fun _ => ())) :=
    PolyTWitness.map (f := fun (_ : Input) (_ : Nat) => ()) (PolyTWitness.const ()) ho
  let hd : PolyTWitness (fun p : Input => (originals p.2).eraseDups) :=
    PolyTWitness.comp (g := fun p : Input => originals p.2) (eraseDups id') ho
  let hu : PolyTWitness (fun p : Input => p.1.length-(originals p.2).eraseDups.length) :=
    PolyTWitness.sub (PolyTWitness.length PolyTWitness.id'.fst) (PolyTWitness.length hd)
  exact PolyTWitness.prodMk ha (PolyTWitness.prodMk (PolyTWitness.append hn hc) hu)

theorem reduced_poly : PolyT reduced := reduced_numbered.toPolyT

/-- The scheduled preparation input is computed from the actual reduction. -/
def preparationInput (x : Input) : PolyTPreparationRun.Input :=
  (x.1,(reduced x).1,(reduced x).2.1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def preparationInput_numbered : PolyTWitness preparationInput := by
  unfold preparationInput
  exact PolyTWitness.prodMk PolyTWitness.id'.fst (PolyTWitness.prodMk (PolyTWitness.fst reduced_numbered) (PolyTWitness.fst (PolyTWitness.snd reduced_numbered)))

theorem preparationInput_poly : PolyT preparationInput := preparationInput_numbered.toPolyT

/-- Multiplicity restoration is bounded by the original unary dimension,
not the numerical magnitude of the reduced model count. -/
def finalize (p : Input × Nat) : Nat := 2^((reduced p.1).2.2)*p.2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def finalize_numbered : PolyTWitness finalize := by
  let hu : PolyTWitness (fun p : Input × Nat => (reduced p.1).2.2) :=
    PolyTWitness.comp (g := fun p : Input × Nat => p.1) (PolyTWitness.snd (PolyTWitness.snd reduced_numbered)) PolyTWitness.id'.fst
  let hun : UnaryWitness (fun p : Input × Nat => (reduced p.1).2.2) := by
    apply PolyTWitness.unary_of_le (g := fun p : Input × Nat => p.1.1.length) (PolyTWitness.unary_of_length PolyTWitness.id'.fst.fst) hu
    intro p
    unfold reduced
    exact Nat.sub_le _ _
  exact PolyTWitness.mul (PolyTWitness.two_pow hun) PolyTWitness.id'.snd

theorem finalize_poly : PolyT finalize := finalize_numbered.toPolyT

#print axioms numbered_eq
#print axioms reduced_eq
#print axioms reduced_poly
#print axioms preparationInput_poly
#print axioms finalize_poly
end GIR.Complexity.PolyTOccurrenceRun
