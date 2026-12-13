import GIR.Geography.Prepared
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

theorem disjoint_poly : PolyT (fun p : Mask × Mask => disjoint p.1 p.2) := by
  have h : PolyT (fun p : Mask × Mask =>
      p.1.length == p.2.length && (p.1.zip p.2).all (fun z => !(z.1 && z.2))) := by
    fun_prop
  exact h.congr fun p => (disjoint_zip p.1 p.2).symm

abbrev SlotData := Mask × Nat
abbrev Query := Mask × Nat × Bool × List Bool

def keep (q : Query) (s : SlotData) : Bool :=
  (s.1.getD q.2.1 false == q.2.2.1) &&
    disjoint q.1 s.1 && q.2.2.2.getD s.2 false

attribute [local fun_prop] disjoint_poly

theorem keep_poly : PolyT (fun p : Query × SlotData => keep p.1 p.2) := by
  unfold keep
  fun_prop

def keyCount (q : Query) (slots : List SlotData) : Int :=
  ((slots.filter (keep q)).length : Int)

attribute [local fun_prop] keep_poly

set_option maxHeartbeats 2000000 in
theorem keyCount_poly : PolyT (fun p : Query × List SlotData => keyCount p.1 p.2) := by
  unfold keyCount
  fun_prop

abbrev VectorInput := List Mask × Nat × Bool × List Bool × List SlotData

def vector (p : VectorInput) : List Int :=
  p.1.map fun u => keyCount (u,p.2.1,p.2.2.1,p.2.2.2.1) p.2.2.2.2

attribute [local fun_prop] keyCount_poly

theorem vector_poly : PolyT vector := by
  unfold vector
  apply PolyT.map (f := fun (p : VectorInput) u =>
    keyCount (u,p.2.1,p.2.2.1,p.2.2.2.1) p.2.2.2.2) <;> fun_prop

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
