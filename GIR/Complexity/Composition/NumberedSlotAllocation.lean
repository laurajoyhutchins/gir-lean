import GIR.Complexity.Geography.PolyTSlotAllocation
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Composition.NumberedPlacementArithmetic
import GIR.Complexity.Composition.NumberedIncidenceProduction

/-! Data-valued ports of the existing certified operations. Original algorithm and resource proofs are retained. -/
namespace GIR.Complexity.PolyTSlotAllocation
open Groundwork GIR.Geography GIR.RobustRetrieval
open PolyTOccupiedCopies PolyTIncidenceProduction PolyTPlacementArithmetic
open PolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def sameType_numbered : PolyTWitness sameType := by
  unfold sameType
  exact PolyTWitness.all (f := fun (p : List Address × List Address) a => p.1.count a == p.2.count a)
    (by numbered_fun) (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def coloredRows_numbered : PolyTWitness coloredRows := by
  unfold coloredRows
  apply PolyTWitness.map (f := fun (p : ColorInput) row => row.map (vertexColor p.1 p.2.1.length)) _ PolyTWitness.id'.snd.snd
  exact PolyTWitness.map (f := fun (p : ColorInput × List Nat) j => vertexColor p.1.1 p.1.2.1.length j)
    (PolyTWitness.comp (g := fun q : (ColorInput × List Nat) × Nat => (q.1.1.1,q.1.1.2.1,q.2)) vertexColorFromWidth_numbered (by numbered_fun)) PolyTWitness.id'.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def predRank_numbered : PolyTWitness predRank := by
  unfold predRank
  exact PolyTWitness.countP (f := fun (p : List (List Address) × (List Address × Nat)) row => sameType (row,p.2.1))
    (PolyTWitness.comp (g := fun q : (List (List Address) × (List Address × Nat)) × List Address => (q.2,q.1.2.1)) sameType_numbered (by numbered_fun)) (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def predColorsData_numbered : PolyTWitness predColorsData := by
  unfold predColorsData
  apply PolyTWitness.map (f := fun (p : ColorsInput) (e : List Address × Nat) => vertexColor p.1 p.2.1.length (predRank (p.2.2,e))) _
    (PolyTWitness.comp zipIdx_numbered PolyTWitness.id'.snd.snd)
  let hr : PolyTWitness (fun q : ColorsInput × (List Address × Nat) => predRank (q.1.2.2,q.2)) :=
    PolyTWitness.comp (g := fun q : ColorsInput × (List Address × Nat) => (q.1.2.2,q.2)) predRank_numbered (by numbered_fun)
  exact PolyTWitness.comp (g := fun q : ColorsInput × (List Address × Nat) => (q.1.1,q.1.2.1,predRank (q.1.2.2,q.2)))
    vertexColorFromWidth_numbered (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (by numbered_fun) hr))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def predicatesData_numbered : PolyTWitness predicatesData := by
  exact PolyTWitness.comp (g := fun p : ColorInput => (p.1,p.2.1,coloredRows p)) predColorsData_numbered
    (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (by numbered_fun) coloredRows_numbered))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def swapData_numbered : PolyTWitness swapData := by
  unfold swapData
  dsimp only
  let hz : PolyTWitness (fun p : SwapInput => p.1.zip (p.2.1.zip p.2.2)) := by numbered_fun
  exact PolyTWitness.prodMk (PolyTWitness.map (f := fun (_ : SwapInput) (t : Bool × Nat × Nat) => if t.1 then t.2.2 else t.2.1) (by numbered_fun) hz)
    (PolyTWitness.map (f := fun (_ : SwapInput) (t : Bool × Nat × Nat) => if t.1 then t.2.1 else t.2.2) (by numbered_fun) hz)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def edges_numbered : PolyTWitness edges := by
  unfold edges
  apply PolyTWitness.flatMap (f := fun (_ : Rows) (e : List Nat × Nat) => e.1.map (fun j => (e.2,j))) _ zipIdx_numbered
  exact PolyTWitness.map (f := fun (p : Rows × (List Nat × Nat)) j => (p.2.2,j)) (by numbered_fun) (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def pairData_numbered : PolyTWitness pairData := by unfold pairData; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def rankData_numbered : PolyTWitness rankData := by
  unfold rankData
  apply PolyTWitness.countP (f := fun (p : RankInput) f => pairData (p.1,f) == pairData (p.1,p.2.2.1)) _ (by numbered_fun)
  exact PolyTWitness.beq' (PolyTWitness.comp (g := fun q : RankInput × Edge => (q.1.1,q.2)) pairData_numbered (by numbered_fun))
    (PolyTWitness.comp (g := fun q : RankInput × Edge => (q.1.1,q.1.2.2.1)) pairData_numbered (by numbered_fun))

-- An explicitly encoded width and a binary half-width; their agreement is
-- needed only for the equality to place, not for the compiler certificate.

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def slotMask_numbered : PolyTWitness slotMask := by
  unfold slotMask
  let hr : PolyTWitness (fun p : SlotInput => rankData p.2) := PolyTWitness.comp rankData_numbered PolyTWitness.id'.snd
  exact PolyTWitness.comp (g := fun p : SlotInput => (p.1.1,p.1.2.1,rankData p.2 % p.1.2.2)) unrankFromWidth_numbered
    (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.mod hr (by numbered_fun))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def slotData_numbered : PolyTWitness slotData := by
  unfold slotData
  dsimp only
  let hr : PolyTWitness (fun p : SlotInput => rankData p.2) := PolyTWitness.comp rankData_numbered PolyTWitness.id'.snd
  let hp : PolyTWitness (fun p : SlotInput => pairData (p.2.1,p.2.2.2.1)) :=
    PolyTWitness.comp (g := fun p : SlotInput => (p.2.1,p.2.2.2.1)) pairData_numbered (by numbered_fun)
  let hs := PolyTWitness.comp swapData_numbered (PolyTWitness.prodMk slotMask_numbered hp)
  exact PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (PolyTWitness.div hr (by numbered_fun)) (PolyTWitness.prodMk hs slotMask_numbered))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def slotsData_numbered : PolyTWitness slotsData := by
  unfold slotsData
  exact PolyTWitness.map (f := fun (p : SlotsInput) e => slotData (p.1,p.2.1,p.2.2,e))
    (PolyTWitness.comp (g := fun q : SlotsInput × (Edge × Nat) => (q.1.1,q.1.2.1,q.1.2.2,q.2)) slotData_numbered (by numbered_fun))
    (PolyTWitness.comp zipIdx_numbered PolyTWitness.id'.snd.snd)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def variablesData_numbered : PolyTWitness variablesData := by
  unfold variablesData
  exact PolyTWitness.map (f := fun (p : PlacementInput) j => vertexColor p.1 p.2.1.length j)
    (PolyTWitness.comp (g := fun q : PlacementInput × Nat => (q.1.1,q.1.2.1,q.2)) vertexColorFromWidth_numbered (by numbered_fun))
    (PolyTWitness.range (PolyTWitness.unary_of_length PolyTWitness.id'.snd.snd.fst))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def placementData_numbered : PolyTWitness placementData := by
  unfold placementData
  dsimp only
  let hk : PolyTWitness (fun p : PlacementInput => p.2.1.length / 2) := by numbered_fun
  let hL : PolyTWitness (fun p : PlacementInput => binomFromWidth (p.2.1,p.2.1.length / 2)) :=
    PolyTWitness.comp (g := fun p : PlacementInput => (p.2.1,p.2.1.length / 2)) binomFromWidth_numbered (PolyTWitness.prodMk (by numbered_fun) hk)
  let hp : PolyTWitness (fun p : PlacementInput => predicatesData (p.1,p.2.1,p.2.2.2)) :=
    PolyTWitness.comp (g := fun p : PlacementInput => (p.1,p.2.1,p.2.2.2)) predicatesData_numbered (by numbered_fun)
  let he : PolyTWitness (fun p : PlacementInput => edges p.2.2.2) := PolyTWitness.comp edges_numbered PolyTWitness.id'.snd.snd.snd
  let hs : PolyTWitness (fun p : PlacementInput => slotsData ((p.2.1,p.2.1.length / 2,binomFromWidth (p.2.1,p.2.1.length / 2)),(variablesData p,predicatesData (p.1,p.2.1,p.2.2.2)),edges p.2.2.2)) :=
    PolyTWitness.comp slotsData_numbered (PolyTWitness.prodMk (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk hk hL))
      (PolyTWitness.prodMk (PolyTWitness.prodMk variablesData_numbered hp) he))
  exact PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk hk (PolyTWitness.prodMk variablesData_numbered (PolyTWitness.prodMk hp hs)))

end GIR.Complexity.PolyTSlotAllocation
