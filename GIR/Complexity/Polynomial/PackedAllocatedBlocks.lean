import GIR.Complexity.Polynomial.PackedBlockResources

/-! Allocated block traversal. The zero row and row catalog are supplied as
data, so binary cap and stride cannot cause an uncharged unary allocation.
The chunking producer is a separate compiler obligation. -/
namespace GIR.Algebra.PackedInteger
open Groundwork
open NumberedPolyTWitness

/-- The padding is charged to existing rows, even on malformed inputs. -/
def collapseAllocated (c : Nat) (zero : List Int) (rows : List (List Int)) :
    List (List Int) :=
  let low := rows.take (c+1)
  low ++ [(rows.drop (c+1)).foldl mergeRows zero] ++ low.map (fun _ => zero)

theorem collapseAllocated_eq (c stride : Nat) (rows : List (List Int))
    (h : c+1 ≤ rows.length) :
    collapseAllocated c (List.replicate stride 0) rows = collapseRows c stride rows := by
  simp only [collapseAllocated, collapseRows, List.map_const', List.length_take,
    Nat.min_eq_left h]

abbrev AllocatedRows := Nat × List Int × List (List Int)

/-- Compile the existing row fold, bounded prefix/drop, and padding map.
No fragment allocates a list of length determined only by a binary cap. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def collapseAllocated_numbered :
    NumberedPolyTWitness (fun p : AllocatedRows => collapseAllocated p.1 p.2.1 p.2.2) := by
  let low : NumberedPolyTWitness (fun p : AllocatedRows => p.2.2.take (p.1+1)) :=
    take (add id'.fst (const 1)) id'.snd.snd
  let tail : NumberedPolyTWitness (fun p : AllocatedRows => p.2.2.drop (p.1+1)) :=
    drop (add id'.fst (const 1)) id'.snd.snd
  let merged : NumberedPolyTWitness (fun p : AllocatedRows =>
      (p.2.2.drop (p.1+1)).foldl mergeRows p.2.1) :=
    comp mergeTail_numbered (prodMk id'.snd.fst tail)
  let pad : NumberedPolyTWitness (fun p : AllocatedRows =>
      (p.2.2.take (p.1+1)).map (fun _ => p.2.1)) :=
    map (f := fun (p : AllocatedRows) (_ : List Int) => p.2.1) id'.fst.snd.fst low
  exact append (append low (cons' merged (const []))) pad

/-- One pass through a previously allocated rectangular block catalog. -/
def blockPassAllocated (c : Nat) (zero : List Int)
    (blocks : List (List (List Int))) : List Int :=
  blocks.flatMap fun rows => (collapseAllocated c zero rows).flatten

abbrev AllocatedBlocks := Nat × List Int × List (List (List Int))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def blockPassAllocated_numbered :
    NumberedPolyTWitness (fun p : AllocatedBlocks => blockPassAllocated p.1 p.2.1 p.2.2) := by
  let step : NumberedPolyTWitness (fun p : AllocatedBlocks × List (List Int) =>
      (collapseAllocated p.1.1 p.1.2.1 p.2).flatten) :=
    flatten (comp collapseAllocated_numbered
      (prodMk id'.fst.fst (prodMk id'.fst.snd.fst id'.snd)))
  exact flatMap (f := fun (p : AllocatedBlocks) rows =>
    (collapseAllocated p.1 p.2.1 rows).flatten) step id'.snd.snd

/-- A complete allocated catalog has the same reduction as the original
pass. The caller supplies the shape proof, not a new semantic backend. -/
theorem blockPassAllocated_eq (c stride : Nat) (blocks : List (List (List Int)))
    (h : ∀ rows ∈ blocks, c+1 ≤ rows.length) :
    blockPassAllocated c (List.replicate stride 0) blocks =
      blocks.flatMap (fun rows => (collapseRows c stride rows).flatten) := by
  induction blocks with
  | nil => rfl
  | cons rows rest ih =>
    have hr := h rows (by simp)
    have ht := ih (fun rows hm => h rows (by simp [hm]))
    simp only [blockPassAllocated, List.flatMap_cons] at ht ⊢
    rw [collapseAllocated_eq c stride rows hr, ht]

#print axioms collapseAllocated_eq
#print axioms collapseAllocated_numbered
#print axioms blockPassAllocated_numbered
#print axioms blockPassAllocated_eq
end GIR.Algebra.PackedInteger
