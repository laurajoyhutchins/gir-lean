import GIR.Complexity.Geography.PolyTPreparationResources
import GIR.SAT.Reduction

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

theorem numberRow_poly : PolyT numberRow := by
  unfold numberRow
  exact PolyT.map (f := fun (p : Nat × List Literal) (l : Literal × Nat) => (p.1+l.2,l.1.2))
    (by fun_prop) (PolyT.comp zipIdx_poly PolyT.id'.snd)

theorem numbered_poly : PolyT (fun p : Nat × Formula => numbered p.2 p.1) := by
  unfold numbered
  apply PolyT.map (f := fun (p : Nat × Formula) (r : List Literal × Nat) => numberRow (p.1+(p.2.take r.2).flatten.length,r.1))
  · exact PolyT.comp numberRow_poly (by fun_prop)
  · exact PolyT.comp zipIdx_poly PolyT.id'.snd

/-- Exact original implication-cycle order, including zero and singleton. -/
def cycleData (ids : List Nat) : Formula :=
  if ids.length < 2 then [] else
    (ids.zip (ids.tail ++ [ids.headD 0])).map fun (j,k) => [(j,false),(k,true)]

theorem cycleData_eq (ids : List Nat) : cycleData ids = cycle ids := by
  cases ids with
  | nil => rfl
  | cons a ids => cases ids <;> rfl

theorem cycleData_poly : PolyT cycleData := by
  unfold cycleData
  fun_prop

def originals (f : Formula) : List Nat := f.flatten.map Prod.fst

def groups (p : Input) : List (List Nat) :=
  (List.range p.1.length).map fun j => ((originals p.2).zipIdx.filter (fun x => x.1 == j)).map Prod.snd

theorem originals_poly : PolyT originals := by unfold originals; fun_prop

theorem groups_poly : PolyT groups := by
  have ho : PolyT (fun p : Input => (originals p.2).zipIdx) :=
    PolyT.comp zipIdx_poly (PolyT.comp originals_poly PolyT.id'.snd)
  have hmap : PolyT (fun p : List (Nat × Nat) × Nat => (p.1.filter (fun x => x.1 == p.2)).map Prod.snd) := by fun_prop
  have hf : PolyT (fun p : Input × Nat => ((originals p.1.2).zipIdx.filter (fun x => x.1 == p.2)).map Prod.snd) :=
    PolyT.comp (g := fun p : Input × Nat => ((originals p.1.2).zipIdx,p.2)) hmap (PolyT.prodMk (PolyT.comp (g := Prod.fst) ho PolyT.id'.fst) PolyT.id'.snd)
  exact PolyT.map hf (PolyT.range (Unary.of_length PolyT.id'.fst))

def reduced (p : Input) : ReducedData :=
  ((originals p.2).map (fun _ => ()),numbered p.2 0 ++ (groups p).flatMap cycleData,
    p.1.length-(originals p.2).eraseDups.length)

theorem reduced_eq (p : Input) : reduced p =
    (List.replicate (reduce p.1.length p.2).n (), (reduce p.1.length p.2).formula,(reduce p.1.length p.2).unused) := by
  unfold reduced reduce groups originals
  simp only [numbered_eq,List.map_const']
  rw [show cycleData = cycle from funext cycleData_eq]

theorem reduced_poly : PolyT reduced := by
  have ho : PolyT (fun p : Input => originals p.2) := PolyT.comp originals_poly PolyT.id'.snd
  have hn : PolyT (fun p : Input => numbered p.2 0) := PolyT.comp (g := fun p : Input => (0,p.2)) numbered_poly (by fun_prop)
  have hc : PolyT (fun p : Input => (groups p).flatMap cycleData) :=
    PolyT.flatMap (f := fun (_ : Input) xs => cycleData xs) (PolyT.comp (g := fun p : Input × List Nat => p.2) cycleData_poly PolyT.id'.snd) groups_poly
  have ha : PolyT (fun p : Input => (originals p.2).map (fun _ => ())) :=
    PolyT.map (f := fun (_ : Input) (_ : Nat) => ()) (PolyT.const ()) ho
  have hd : PolyT (fun p : Input => (originals p.2).eraseDups) :=
    PolyT.comp (g := fun p : Input => originals p.2) eraseDups_poly ho
  have hu : PolyT (fun p : Input => p.1.length-(originals p.2).eraseDups.length) :=
    PolyT.sub (PolyT.length PolyT.id'.fst) (PolyT.length hd)
  exact PolyT.prodMk ha (PolyT.prodMk (PolyT.append hn hc) hu)

/-- The scheduled preparation input is computed from the actual reduction. -/
def preparationInput (x : Input) : PolyTPreparationRun.Input :=
  (x.1,(reduced x).1,(reduced x).2.1)

theorem preparationInput_poly : PolyT preparationInput := by
  unfold preparationInput
  exact PolyT.prodMk PolyT.id'.fst (PolyT.prodMk (PolyT.fst reduced_poly) (PolyT.fst (PolyT.snd reduced_poly)))

/-- Multiplicity restoration is bounded by the original unary dimension,
not the numerical magnitude of the reduced model count. -/
def finalize (p : Input × Nat) : Nat := 2^((reduced p.1).2.2)*p.2

theorem finalize_poly : PolyT finalize := by
  have hu : PolyT (fun p : Input × Nat => (reduced p.1).2.2) :=
    PolyT.comp (g := fun p : Input × Nat => p.1) (PolyT.snd (PolyT.snd reduced_poly)) PolyT.id'.fst
  have hun : Unary (fun p : Input × Nat => (reduced p.1).2.2) := by
    apply Unary.of_le (g := fun p : Input × Nat => p.1.1.length) (Unary.of_length PolyT.id'.fst.fst) hu
    intro p
    unfold reduced
    exact Nat.sub_le _ _
  exact PolyT.mul (PolyT.two_pow hun) PolyT.id'.snd

#print axioms numbered_eq
#print axioms reduced_eq
#print axioms reduced_poly
#print axioms preparationInput_poly
#print axioms finalize_poly
end GIR.Complexity.PolyTOccurrenceRun
