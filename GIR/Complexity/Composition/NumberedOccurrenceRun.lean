import GIR.Complexity.Composition.PolyTOccurrenceRun
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedSlotAllocation
import GIR.Complexity.Composition.NumberedIncidenceProduction

/-! Data-valued ports of the existing certified operations. Original algorithm and resource proofs are retained. -/
namespace GIR.Complexity.PolyTOccurrenceRun
open Groundwork GIR.SAT.Occurrence GIR.CNF
open PolyTScheduledWidth PolyTIncidenceProduction PolyTOccupiedCopies
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def numberRow_numbered : NumberedPolyTWitness numberRow := by
  unfold numberRow
  exact NumberedPolyTWitness.map (f := fun (p : Nat × List Literal) (l : Literal × Nat) => (p.1+l.2,l.1.2))
    (by numbered_fun) (NumberedPolyTWitness.comp zipIdx_numbered NumberedPolyTWitness.id'.snd)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def numbered_numbered : NumberedPolyTWitness (fun p : Nat × Formula => numbered p.2 p.1) := by
  unfold numbered
  apply NumberedPolyTWitness.map (f := fun (p : Nat × Formula) (r : List Literal × Nat) => numberRow (p.1+(p.2.take r.2).flatten.length,r.1))
  · exact NumberedPolyTWitness.comp numberRow_numbered (by numbered_fun)
  · exact NumberedPolyTWitness.comp zipIdx_numbered NumberedPolyTWitness.id'.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def cycleData_numbered : NumberedPolyTWitness cycleData := by
  let h : NumberedPolyTWitness (fun ids : List Nat =>
      if ids.length < 2 then [] else
        (ids.zip (ids.tail ++ [ids.headD 0])).map
          (fun p : Nat × Nat => [(p.1,false),(p.2,true)])) := by
    numbered_fun
  exact h.congr fun ids => by
    by_cases hs : ids.length < 2
    · simp [cycleData, hs]
    · simp only [cycleData, if_neg hs]
      apply List.map_congr_left
      intro p _
      cases p
      rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def originals_numbered : NumberedPolyTWitness originals := by unfold originals; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def groups_numbered : NumberedPolyTWitness groups := by
  let ho : NumberedPolyTWitness (fun p : Input => (originals p.2).zipIdx) :=
    NumberedPolyTWitness.comp zipIdx_numbered (NumberedPolyTWitness.comp originals_numbered NumberedPolyTWitness.id'.snd)
  let hmap : NumberedPolyTWitness (fun p : List (Nat × Nat) × Nat => (p.1.filter (fun x => x.1 == p.2)).map Prod.snd) := by numbered_fun
  let hf : NumberedPolyTWitness (fun p : Input × Nat => ((originals p.1.2).zipIdx.filter (fun x => x.1 == p.2)).map Prod.snd) :=
    NumberedPolyTWitness.comp (g := fun p : Input × Nat => ((originals p.1.2).zipIdx,p.2)) hmap (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp (g := Prod.fst) ho NumberedPolyTWitness.id'.fst) NumberedPolyTWitness.id'.snd)
  exact NumberedPolyTWitness.map hf (NumberedPolyTWitness.range (NumberedPolyTWitness.unary_of_length NumberedPolyTWitness.id'.fst))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def reduced_numbered : NumberedPolyTWitness reduced := by
  let ho : NumberedPolyTWitness (fun p : Input => originals p.2) := NumberedPolyTWitness.comp originals_numbered NumberedPolyTWitness.id'.snd
  let hn : NumberedPolyTWitness (fun p : Input => numbered p.2 0) := NumberedPolyTWitness.comp (g := fun p : Input => (0,p.2)) numbered_numbered (by numbered_fun)
  let hc : NumberedPolyTWitness (fun p : Input => (groups p).flatMap cycleData) :=
    NumberedPolyTWitness.flatMap (f := fun (_ : Input) xs => cycleData xs) (NumberedPolyTWitness.comp (g := fun p : Input × List Nat => p.2) cycleData_numbered NumberedPolyTWitness.id'.snd) groups_numbered
  let ha : NumberedPolyTWitness (fun p : Input => (originals p.2).map (fun _ => ())) :=
    NumberedPolyTWitness.map (f := fun (_ : Input) (_ : Nat) => ()) (NumberedPolyTWitness.const ()) ho
  let hd : NumberedPolyTWitness (fun p : Input => (originals p.2).eraseDups) :=
    NumberedPolyTWitness.comp (g := fun p : Input => originals p.2) (eraseDups id') ho
  let hu : NumberedPolyTWitness (fun p : Input => p.1.length-(originals p.2).eraseDups.length) :=
    NumberedPolyTWitness.sub (NumberedPolyTWitness.length NumberedPolyTWitness.id'.fst) (NumberedPolyTWitness.length hd)
  exact NumberedPolyTWitness.prodMk ha (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.append hn hc) hu)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def preparationInput_numbered : NumberedPolyTWitness preparationInput := by
  unfold preparationInput
  exact NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.fst reduced_numbered) (NumberedPolyTWitness.fst (NumberedPolyTWitness.snd reduced_numbered)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def finalize_numbered : NumberedPolyTWitness finalize := by
  let hu : NumberedPolyTWitness (fun p : Input × Nat => (reduced p.1).2.2) :=
    NumberedPolyTWitness.comp (g := fun p : Input × Nat => p.1) (NumberedPolyTWitness.snd (NumberedPolyTWitness.snd reduced_numbered)) NumberedPolyTWitness.id'.fst
  let hun : UnaryWitness (fun p : Input × Nat => (reduced p.1).2.2) := by
    apply NumberedPolyTWitness.unary_of_le (g := fun p : Input × Nat => p.1.1.length) (NumberedPolyTWitness.unary_of_length NumberedPolyTWitness.id'.fst.fst) hu
    intro p
    unfold reduced
    exact Nat.sub_le _ _
  exact NumberedPolyTWitness.mul (NumberedPolyTWitness.two_pow hun) NumberedPolyTWitness.id'.snd

end GIR.Complexity.PolyTOccurrenceRun
