import GIR.Complexity.Composition.PolyTOccurrenceRun
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Composition.NumberedSlotAllocation
import GIR.Complexity.Composition.NumberedIncidenceProduction

/-! Data-valued ports of the existing certified operations. Original algorithm and resource proofs are retained. -/
namespace GIR.Complexity.PolyTOccurrenceRun
open Groundwork GIR.SAT.Occurrence GIR.CNF
open PolyTScheduledWidth PolyTIncidenceProduction PolyTOccupiedCopies
open PolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def numberRow_numbered : PolyTWitness numberRow := by
  unfold numberRow
  exact PolyTWitness.map (f := fun (p : Nat × List Literal) (l : Literal × Nat) => (p.1+l.2,l.1.2))
    (by numbered_fun) (PolyTWitness.comp zipIdx_numbered PolyTWitness.id'.snd)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def numbered_numbered : PolyTWitness (fun p : Nat × Formula => numbered p.2 p.1) := by
  unfold numbered
  apply PolyTWitness.map (f := fun (p : Nat × Formula) (r : List Literal × Nat) => numberRow (p.1+(p.2.take r.2).flatten.length,r.1))
  · exact PolyTWitness.comp numberRow_numbered (by numbered_fun)
  · exact PolyTWitness.comp zipIdx_numbered PolyTWitness.id'.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def originals_numbered : PolyTWitness originals := by unfold originals; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def groups_numbered : PolyTWitness groups := by
  let ho : PolyTWitness (fun p : Input => (originals p.2).zipIdx) :=
    PolyTWitness.comp zipIdx_numbered (PolyTWitness.comp originals_numbered PolyTWitness.id'.snd)
  let hmap : PolyTWitness (fun p : List (Nat × Nat) × Nat => (p.1.filter (fun x => x.1 == p.2)).map Prod.snd) := by numbered_fun
  let hf : PolyTWitness (fun p : Input × Nat => ((originals p.1.2).zipIdx.filter (fun x => x.1 == p.2)).map Prod.snd) :=
    PolyTWitness.comp (g := fun p : Input × Nat => ((originals p.1.2).zipIdx,p.2)) hmap (PolyTWitness.prodMk (PolyTWitness.comp (g := Prod.fst) ho PolyTWitness.id'.fst) PolyTWitness.id'.snd)
  exact PolyTWitness.map hf (PolyTWitness.range (PolyTWitness.unary_of_length PolyTWitness.id'.fst))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def preparationInput_numbered : PolyTWitness preparationInput := by
  unfold preparationInput
  exact PolyTWitness.prodMk PolyTWitness.id'.fst (PolyTWitness.prodMk (PolyTWitness.fst reduced_numbered) (PolyTWitness.fst (PolyTWitness.snd reduced_numbered)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def finalize_numbered : PolyTWitness finalize := by
  let hu : PolyTWitness (fun p : Input × Nat => (reduced p.1).2.2) :=
    PolyTWitness.comp (g := fun p : Input × Nat => p.1) (PolyTWitness.snd (PolyTWitness.snd reduced_numbered)) PolyTWitness.id'.fst
  let hun : UnaryWitness (fun p : Input × Nat => (reduced p.1).2.2) := by
    apply PolyTWitness.unary_of_le (g := fun p : Input × Nat => p.1.1.length) (PolyTWitness.unary_of_length PolyTWitness.id'.fst.fst) hu
    intro p
    unfold reduced
    exact Nat.sub_le _ _
  exact PolyTWitness.mul (PolyTWitness.two_pow hun) PolyTWitness.id'.snd

end GIR.Complexity.PolyTOccurrenceRun
