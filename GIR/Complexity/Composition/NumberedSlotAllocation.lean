import GIR.Complexity.Geography.PolyTSlotAllocation
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedPlacementArithmetic
import GIR.Complexity.Composition.NumberedIncidenceProduction

/-! Data-valued ports of the existing certified operations. Original algorithm and resource proofs are retained. -/
namespace GIR.Complexity.PolyTSlotAllocation
open Groundwork GIR.Geography GIR.RobustRetrieval
open PolyTOccupiedCopies PolyTIncidenceProduction PolyTPlacementArithmetic
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def sameType_numbered : NumberedPolyTWitness sameType := by
  unfold sameType
  exact NumberedPolyTWitness.all (f := fun (p : List Address × List Address) a => p.1.count a == p.2.count a)
    (by numbered_fun) (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def coloredRows_numbered : NumberedPolyTWitness coloredRows := by
  unfold coloredRows
  apply NumberedPolyTWitness.map (f := fun (p : ColorInput) row => row.map (vertexColor p.1 p.2.1.length)) _ NumberedPolyTWitness.id'.snd.snd
  exact NumberedPolyTWitness.map (f := fun (p : ColorInput × List Nat) j => vertexColor p.1.1 p.1.2.1.length j)
    (NumberedPolyTWitness.comp (g := fun q : (ColorInput × List Nat) × Nat => (q.1.1.1,q.1.1.2.1,q.2)) vertexColorFromWidth_numbered (by numbered_fun)) NumberedPolyTWitness.id'.snd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def predRank_numbered : NumberedPolyTWitness predRank := by
  unfold predRank
  exact NumberedPolyTWitness.countP (f := fun (p : List (List Address) × (List Address × Nat)) row => sameType (row,p.2.1))
    (NumberedPolyTWitness.comp (g := fun q : (List (List Address) × (List Address × Nat)) × List Address => (q.2,q.1.2.1)) sameType_numbered (by numbered_fun)) (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def predColorsData_numbered : NumberedPolyTWitness predColorsData := by
  unfold predColorsData
  apply NumberedPolyTWitness.map (f := fun (p : ColorsInput) (e : List Address × Nat) => vertexColor p.1 p.2.1.length (predRank (p.2.2,e))) _
    (NumberedPolyTWitness.comp zipIdx_numbered NumberedPolyTWitness.id'.snd.snd)
  let hr : NumberedPolyTWitness (fun q : ColorsInput × (List Address × Nat) => predRank (q.1.2.2,q.2)) :=
    NumberedPolyTWitness.comp (g := fun q : ColorsInput × (List Address × Nat) => (q.1.2.2,q.2)) predRank_numbered (by numbered_fun)
  exact NumberedPolyTWitness.comp (g := fun q : ColorsInput × (List Address × Nat) => (q.1.1,q.1.2.1,predRank (q.1.2.2,q.2)))
    vertexColorFromWidth_numbered (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk (by numbered_fun) hr))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def predicatesData_numbered : NumberedPolyTWitness predicatesData := by
  exact NumberedPolyTWitness.comp (g := fun p : ColorInput => (p.1,p.2.1,coloredRows p)) predColorsData_numbered
    (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk (by numbered_fun) coloredRows_numbered))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def swapData_numbered : NumberedPolyTWitness swapData := by
  unfold swapData
  dsimp only
  let hz : NumberedPolyTWitness (fun p : SwapInput => p.1.zip (p.2.1.zip p.2.2)) := by numbered_fun
  exact NumberedPolyTWitness.prodMk (NumberedPolyTWitness.map (f := fun (_ : SwapInput) (t : Bool × Nat × Nat) => if t.1 then t.2.2 else t.2.1) (by numbered_fun) hz)
    (NumberedPolyTWitness.map (f := fun (_ : SwapInput) (t : Bool × Nat × Nat) => if t.1 then t.2.1 else t.2.2) (by numbered_fun) hz)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def edges_numbered : NumberedPolyTWitness edges := by
  unfold edges
  apply NumberedPolyTWitness.flatMap (f := fun (_ : Rows) (e : List Nat × Nat) => e.1.map (fun j => (e.2,j))) _ zipIdx_numbered
  exact NumberedPolyTWitness.map (f := fun (p : Rows × (List Nat × Nat)) j => (p.2.2,j)) (by numbered_fun) (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def pairData_numbered : NumberedPolyTWitness pairData := by unfold pairData; numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def rankData_numbered : NumberedPolyTWitness rankData := by
  unfold rankData
  apply NumberedPolyTWitness.countP (f := fun (p : RankInput) f => pairData (p.1,f) == pairData (p.1,p.2.2.1)) _ (by numbered_fun)
  exact NumberedPolyTWitness.beq' (NumberedPolyTWitness.comp (g := fun q : RankInput × Edge => (q.1.1,q.2)) pairData_numbered (by numbered_fun))
    (NumberedPolyTWitness.comp (g := fun q : RankInput × Edge => (q.1.1,q.1.2.2.1)) pairData_numbered (by numbered_fun))

-- An explicitly encoded width and a binary half-width; their agreement is
-- needed only for the equality to place, not for the compiler certificate.

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def slotMask_numbered : NumberedPolyTWitness slotMask := by
  unfold slotMask
  let hr : NumberedPolyTWitness (fun p : SlotInput => rankData p.2) := NumberedPolyTWitness.comp rankData_numbered NumberedPolyTWitness.id'.snd
  exact NumberedPolyTWitness.comp (g := fun p : SlotInput => (p.1.1,p.1.2.1,rankData p.2 % p.1.2.2)) unrankFromWidth_numbered
    (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.mod hr (by numbered_fun))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def slotData_numbered : NumberedPolyTWitness slotData := by
  unfold slotData
  dsimp only
  let hr : NumberedPolyTWitness (fun p : SlotInput => rankData p.2) := NumberedPolyTWitness.comp rankData_numbered NumberedPolyTWitness.id'.snd
  let hp : NumberedPolyTWitness (fun p : SlotInput => pairData (p.2.1,p.2.2.2.1)) :=
    NumberedPolyTWitness.comp (g := fun p : SlotInput => (p.2.1,p.2.2.2.1)) pairData_numbered (by numbered_fun)
  let hs := NumberedPolyTWitness.comp swapData_numbered (NumberedPolyTWitness.prodMk slotMask_numbered hp)
  exact NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.div hr (by numbered_fun)) (NumberedPolyTWitness.prodMk hs slotMask_numbered))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def slotsData_numbered : NumberedPolyTWitness slotsData := by
  unfold slotsData
  exact NumberedPolyTWitness.map (f := fun (p : SlotsInput) e => slotData (p.1,p.2.1,p.2.2,e))
    (NumberedPolyTWitness.comp (g := fun q : SlotsInput × (Edge × Nat) => (q.1.1,q.1.2.1,q.1.2.2,q.2)) slotData_numbered (by numbered_fun))
    (NumberedPolyTWitness.comp zipIdx_numbered NumberedPolyTWitness.id'.snd.snd)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def variablesData_numbered : NumberedPolyTWitness variablesData := by
  unfold variablesData
  exact NumberedPolyTWitness.map (f := fun (p : PlacementInput) j => vertexColor p.1 p.2.1.length j)
    (NumberedPolyTWitness.comp (g := fun q : PlacementInput × Nat => (q.1.1,q.1.2.1,q.2)) vertexColorFromWidth_numbered (by numbered_fun))
    (NumberedPolyTWitness.range (NumberedPolyTWitness.unary_of_length NumberedPolyTWitness.id'.snd.snd.fst))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def placementData_numbered : NumberedPolyTWitness placementData := by
  unfold placementData
  dsimp only
  let hk : NumberedPolyTWitness (fun p : PlacementInput => p.2.1.length / 2) := by numbered_fun
  let hL : NumberedPolyTWitness (fun p : PlacementInput => binomFromWidth (p.2.1,p.2.1.length / 2)) :=
    NumberedPolyTWitness.comp (g := fun p : PlacementInput => (p.2.1,p.2.1.length / 2)) binomFromWidth_numbered (NumberedPolyTWitness.prodMk (by numbered_fun) hk)
  let hp : NumberedPolyTWitness (fun p : PlacementInput => predicatesData (p.1,p.2.1,p.2.2.2)) :=
    NumberedPolyTWitness.comp (g := fun p : PlacementInput => (p.1,p.2.1,p.2.2.2)) predicatesData_numbered (by numbered_fun)
  let he : NumberedPolyTWitness (fun p : PlacementInput => edges p.2.2.2) := NumberedPolyTWitness.comp edges_numbered NumberedPolyTWitness.id'.snd.snd.snd
  let hs : NumberedPolyTWitness (fun p : PlacementInput => slotsData ((p.2.1,p.2.1.length / 2,binomFromWidth (p.2.1,p.2.1.length / 2)),(variablesData p,predicatesData (p.1,p.2.1,p.2.2.2)),edges p.2.2.2)) :=
    NumberedPolyTWitness.comp slotsData_numbered (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk hk hL))
      (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.prodMk variablesData_numbered hp) he))
  exact NumberedPolyTWitness.prodMk (by numbered_fun) (NumberedPolyTWitness.prodMk hk (NumberedPolyTWitness.prodMk variablesData_numbered (NumberedPolyTWitness.prodMk hp hs)))

end GIR.Complexity.PolyTSlotAllocation
