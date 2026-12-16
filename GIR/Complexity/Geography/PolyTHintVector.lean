import GIR.Geography.Prepared
import GIR.Complexity.Composition.PolyTWitnessDerived
import ToTuring.Lib.Int
import ToTuring.Lib.List2

/-! The actual hint counts on typed slot data. Reuse the shared compiler's
zip, all, filter and map operations. No selector archive, manually allocated
ports or deduplication of variable occurrences. The caller still has to
produce the typed slot projection and assignment within its resource bound. -/
namespace GIR.Complexity.PolyTHintVector
open Groundwork GIR.Geography GIR.RobustRetrieval

theorem disjoint_zip (u v : Mask) :
    disjoint u v = (u.length == v.length && (u.zip v).all (fun z => !(z.1 && z.2))) := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      cases a <;> cases b <;>
        simp [disjoint, ih, Bool.and_comm]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def disjoint_numbered : PolyTWitness (fun p : Mask × Mask => disjoint p.1 p.2) := by
  let h : PolyTWitness (fun p : Mask × Mask =>
      p.1.length == p.2.length && (p.1.zip p.2).all (fun z => !(z.1 && z.2))) := by
    numbered_fun
  exact h.congr fun p => (disjoint_zip p.1 p.2).symm

theorem disjoint_poly : PolyT (fun p : Mask × Mask => disjoint p.1 p.2) := disjoint_numbered.toPolyT

abbrev SlotData := Mask × Nat
abbrev Query := Mask × Nat × Bool × List Bool

def keep (q : Query) (s : SlotData) : Bool :=
  (s.1.getD q.2.1 false == q.2.2.1) &&
    disjoint q.1 s.1 && q.2.2.2.getD s.2 false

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

theorem keep_poly : PolyT (fun p : Query × SlotData => keep p.1 p.2) := keep_numbered.toPolyT

def keyCount (q : Query) (slots : List SlotData) : Int :=
  ((slots.filter (keep q)).length : Int)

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

theorem keyCount_poly : PolyT (fun p : Query × List SlotData => keyCount p.1 p.2) := keyCount_numbered.toPolyT

abbrev VectorInput := List Mask × Nat × Bool × List Bool × List SlotData

def vector (p : VectorInput) : List Int :=
  p.1.map fun u => keyCount (u,p.2.1,p.2.2.1,p.2.2.2.1) p.2.2.2.2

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

theorem vector_poly : PolyT vector := vector_numbered.toPolyT

/-- Preserve the actual hintVector, including repeated slot IDs. The
axis premise rules out out-of-range default reads; assignment is given
by its explicit finite bit list, not an opaque function oracle. -/
theorem vector_eq_hintVector (keys : List Mask) (b : List Slot)
    (axis : Nat) (right : Bool) (bits : List Bool)
    (ha : ∀ s ∈ b, axis < s.mask.length) :
    vector (keys,axis,right,bits,b.map (fun s => (s.mask,s.edge.2))) =
      hintVector keys b (fun j => bits.getD j false) (fun s => s.mask[axis]! == right) := by
  unfold vector hintVector
  apply List.map_congr_left
  intro u _
  unfold keyCount
  rw [List.filter_map, List.length_map]
  have he : b.filter (keep (u,axis,right,bits) ∘ (fun s : Slot => (s.mask,s.edge.2))) =
      b.filter (fun s => (s.mask[axis]! == right) && disjoint u s.mask && bits.getD s.edge.2 false) := by
    apply List.filter_congr
    intro s hs
    have h := ha s hs
    simp [keep, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, getElem!_pos s.mask axis h]
  rw [he]

#print axioms disjoint_zip
#print axioms disjoint_poly
#print axioms keep_poly
#print axioms keyCount_poly
#print axioms vector_poly
#print axioms vector_eq_hintVector
end GIR.Complexity.PolyTHintVector
