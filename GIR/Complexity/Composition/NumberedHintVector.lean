import GIR.Complexity.Geography.PolyTHintVector
import GIR.Complexity.Composition.PolyTWitnessDerived

/-! Numbered counterpart of the original compiler certificate, with unchanged operations and proof bounds. -/
namespace GIR.Complexity.PolyTHintVector
open Groundwork GIR.Geography GIR.RobustRetrieval
open PolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def disjoint_numbered : PolyTWitness (fun p : Mask × Mask => disjoint p.1 p.2) := by
  let h : PolyTWitness (fun p : Mask × Mask =>
      p.1.length == p.2.length && (p.1.zip p.2).all (fun z => !(z.1 && z.2))) := by
    numbered_fun
  exact h.congr fun p => (disjoint_zip p.1 p.2).symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def keep_numbered : PolyTWitness (fun p : Query × SlotData => keep p.1 p.2) := by
  let hd : PolyTWitness (fun p : Query × SlotData => disjoint p.1.1 p.2.1) :=
    PolyTWitness.comp (g := fun p : Query × SlotData => (p.1.1,p.2.1))
      disjoint_numbered (by numbered_fun)
  let hs : PolyTWitness (fun p : Query × SlotData => p.2.1.getD p.1.2.1 false == p.1.2.2.1) := by
    numbered_fun
  let hx : PolyTWitness (fun p : Query × SlotData => p.1.2.2.2.getD p.2.2 false) := by
    numbered_fun
  exact PolyTWitness.and' (PolyTWitness.and' hs hd) hx

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def keyCount_numbered : PolyTWitness (fun p : Query × List SlotData => keyCount p.1 p.2) := by
  let hf : PolyTWitness (fun p : (Query × List SlotData) × SlotData => keep p.1.1 p.2) :=
    PolyTWitness.comp (g := fun p : (Query × List SlotData) × SlotData => (p.1.1,p.2))
      keep_numbered (by numbered_fun)
  let hl : PolyTWitness (fun p : Query × List SlotData => p.2.filter (keep p.1)) :=
    PolyTWitness.filter (f := fun (p : Query × List SlotData) s => keep p.1 s) hf (by numbered_fun)
  let hn : PolyTWitness (fun xs : List SlotData => xs.length) := by numbered_fun
  let hc : PolyTWitness (fun p : Query × List SlotData => (p.2.filter (keep p.1)).length) :=
    PolyTWitness.comp (g := fun p : Query × List SlotData => p.2.filter (keep p.1)) hn hl
  exact PolyTWitness.natCast hc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def vector_numbered : PolyTWitness vector := by
  unfold vector
  apply PolyTWitness.map (f := fun (p : VectorInput) u =>
    keyCount (u,p.2.1,p.2.2.1,p.2.2.2.1) p.2.2.2.2)
  · exact PolyTWitness.comp (g := fun p : VectorInput × Mask =>
      ((p.2,p.1.2.1,p.1.2.2.1,p.1.2.2.2.1),p.1.2.2.2.2))
      keyCount_numbered (by numbered_fun)
  · numbered_fun

end GIR.Complexity.PolyTHintVector
