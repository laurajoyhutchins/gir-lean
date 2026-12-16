import GIR.Algebra.PackedBlocks
import GIR.Complexity.Polynomial.PolyTRows

/-! Exact scalar-addition accounting for the sequential row merge.
This counts visits of signed addition, not binary-machine steps. -/
namespace GIR.Algebra.PackedInteger

open Groundwork

/-- Actual packed row operations share the dense compiler's numbered
signed addition and bounded fold. Scalar-addition meters below remain
separate from the encoded machine time certificate. -/
def mergeRows_numbered : NumberedPolyTWitness
    (fun p : List Int × List Int => mergeRows p.1 p.2) :=
  GIR.Complexity.PolyTRows.zipWithAdd_numbered

def mergeTail_numbered : NumberedPolyTWitness
    (fun p : List Int × List (List Int) => p.2.foldl mergeRows p.1) :=
  GIR.Complexity.PolyTRows.foldRows_numbered

#print axioms mergeRows_numbered
#print axioms mergeTail_numbered

def mergeRowsMetered : List Int → List Int → List Int × Nat
  | x::xs, y::ys =>
    let p := mergeRowsMetered xs ys
    ((x+y)::p.1,p.2+1)
  | _, _ => ([],0)

theorem mergeRowsMetered_eq (xs ys : List Int) :
    mergeRowsMetered xs ys = (mergeRows xs ys, min xs.length ys.length) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp [mergeRowsMetered, mergeRows]
    | cons y ys =>
      simp [mergeRowsMetered, mergeRows, ih ys, Nat.succ_min_succ]

def mergeTailMetered (rows : List (List Int)) (acc : List Int × Nat) : List Int × Nat :=
  rows.foldl (fun s row =>
    let t := mergeRowsMetered s.1 row
    (t.1,s.2+t.2)) acc

theorem mergeTailMetered_eq (stride : Nat) (rows : List (List Int)) (acc : List Int) (cost : Nat)
    (ha : acc.length = stride) (hr : ∀ row ∈ rows, row.length = stride) :
    mergeTailMetered rows (acc,cost) = (rows.foldl mergeRows acc, cost + rows.length * stride) := by
  induction rows generalizing acc cost with
  | nil => simp [mergeTailMetered]
  | cons r rs ih =>
    have he := hr r (by simp)
    have hm := mergeRows_length acc r (ha.trans he.symm)
    unfold mergeTailMetered
    rw [List.foldl_cons]
    change mergeTailMetered rs ((mergeRowsMetered acc r).1,cost+(mergeRowsMetered acc r).2) = _
    rw [mergeRowsMetered_eq, ha, he, Nat.min_self]
    simp only [List.foldl_cons, List.length_cons]
    rw [ih _ _ (hm.trans ha) (fun row h => hr row (by simp [h]))]
    rw [Nat.succ_mul]
    congr 1 <;> omega

/-- The only scalar additions of a block collapse are in the tail merge. -/
def collapseRowsMetered (c stride : Nat) (rows : List (List Int)) : List (List Int) × Nat :=
  let zero := List.replicate stride (0 : Int)
  let t := mergeTailMetered (rows.drop (c+1)) (zero,0)
  (rows.take (c+1) ++ [t.1] ++ List.replicate (c+1) zero,t.2)

theorem collapseRowsMetered_eq (c stride : Nat) (rows : List (List Int))
    (h : rows.length = guardRadix c) (hr : ∀ row ∈ rows, row.length = stride) :
    collapseRowsMetered c stride rows = (collapseRows c stride rows, (c+2)*stride) := by
  unfold collapseRowsMetered collapseRows
  dsimp only
  rw [mergeTailMetered_eq stride _ _ _ (by simp) (fun row hm => hr row (List.mem_of_mem_drop hm))]
  simp only [List.length_drop, h, Nat.zero_add]
  have he : guardRadix c - (c+1) = c+2 := by unfold guardRadix; omega
  rw [he]

/-- Meter one pass, preserving the same chunks and output order. -/
def blockPassMetered (c stride : Nat) (ds : List Int) : List Int × Nat :=
  let blocks := (chunks (guardRadix c*stride) ds.length ds).map fun block =>
    collapseRowsMetered c stride (chunks stride (guardRadix c) block)
  (blocks.flatMap (fun p => p.1.flatten), (blocks.map Prod.snd).sum)

private theorem blockListMetered_eq (c stride : Nat) (blocks : List (List Int))
    (hs : 0 < stride) (hr : ∀ b ∈ blocks, b.length = guardRadix c*stride) :
    let bs := blocks.map fun block => collapseRowsMetered c stride (chunks stride (guardRadix c) block)
    (bs.flatMap (fun p => p.1.flatten), (bs.map Prod.snd).sum) =
      (blocks.flatMap (fun block => (collapseRows c stride (chunks stride (guardRadix c) block)).flatten),
        blocks.length*((c+2)*stride)) := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    have hd : b.length = stride*guardRadix c := by rw [hr b (by simp), Nat.mul_comm]
    obtain ⟨hl,hr',_⟩ := chunks_exact stride (guardRadix c) (guardRadix c) b hs (by omega) hd
    have hh := collapseRowsMetered_eq c stride _ hl hr'
    have ht := ih (fun r hm => hr r (by simp [hm]))
    dsimp only at ht ⊢
    simp only [List.map_cons, hh, List.flatMap_cons, List.sum_cons, List.length_cons]
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg Prod.snd ht
    dsimp only at h1 h2
    rw [h1, h2, Nat.add_mul bs.length 1 ((c+2)*stride), Nat.one_mul]
    congr 1
    omega

theorem blockPassMetered_eq (c stride n : Nat) (ds : List Int)
    (hs : 0 < stride) (hd : ds.length = (guardRadix c*stride)*n) :
    blockPassMetered c stride ds = (blockPass c stride ds, n*((c+2)*stride)) := by
  have hR : 0 < guardRadix c := by unfold guardRadix; omega
  have hp : 0 < guardRadix c*stride := Nat.mul_pos hR hs
  have hn : n ≤ ds.length := by rw [hd]; exact Nat.le_mul_of_pos_left n hp
  obtain ⟨hl,hr,_⟩ := chunks_exact (guardRadix c*stride) ds.length n ds hp hn hd
  unfold blockPassMetered blockPass
  rw [blockListMetered_eq c stride _ hs hr, hl]

def blockReduceMeteredFrom (c : Nat) : Nat → List Bool → List Int → List Int × Nat
  | _, [], ds => (ds,0)
  | stride, _::axes, ds =>
    let p := blockPassMetered c stride ds
    let q := blockReduceMeteredFrom c (stride*guardRadix c) axes p.1
    (q.1,p.2+q.2)

/-- Exact addition count as a division-free identity. Each pass preserves
length and uses the same fraction (c+2)/guardRadix c of the cells. -/
theorem blockReduceMeteredFrom_spec (c stride : Nat) (axes : List Bool) (ds : List Int)
    (hs : 0 < stride) (hd : ds.length = stride*guardRadix c^axes.length*(c+1)) :
    (blockReduceMeteredFrom c stride axes ds).1 = blockReduceFrom c stride axes ds ∧
    (blockReduceMeteredFrom c stride axes ds).2 * guardRadix c =
      axes.length * ds.length * (c+2) := by
  induction axes generalizing stride ds with
  | nil => simp [blockReduceMeteredFrom, blockReduceFrom]
  | cons x axes ih =>
    have hR : 0 < guardRadix c := by unfold guardRadix; omega
    let n := guardRadix c^axes.length*(c+1)
    have hd' : ds.length = (guardRadix c*stride)*n := by
      rw [hd, List.length_cons, Nat.pow_succ]
      dsimp [n]; ac_rfl
    have hp := blockPassMetered_eq c stride n ds hs hd'
    have hl := (blockPass_observe c stride n ds (fun _ => 0) hs hd').1
    have hshape : (blockPass c stride ds).length = (stride*guardRadix c)*guardRadix c^axes.length*(c+1) := by
      rw [hl, hd, List.length_cons, Nat.pow_succ]; ac_rfl
    obtain ⟨hv,hcost⟩ := ih (stride*guardRadix c) (blockPass c stride ds) (Nat.mul_pos hs hR) hshape
    simp only [blockReduceMeteredFrom, hp, blockReduceFrom, hv, true_and, List.length_cons]
    rw [Nat.add_mul, hcost, hl]
    have hterm : n*((c+2)*stride)*guardRadix c = ds.length*(c+2) := by
      rw [hd']; ac_rfl
    rw [hterm, Nat.add_mul axes.length 1 ds.length, Nat.one_mul, Nat.add_mul]
    omega

/-- A simple bound useful for composition with the binary-arithmetic cost. -/
theorem blockReduceMetered_additions_le (c : Nat) (axes : List Bool) (ds : List Int)
    (hd : ds.length = guardCells c axes.length) :
    (blockReduceMeteredFrom c 1 axes ds).2 ≤ axes.length * ds.length := by
  have hshape : ds.length = 1*guardRadix c^axes.length*(c+1) := by
    simpa [guardCells, cells] using hd
  have he := (blockReduceMeteredFrom_spec c 1 axes ds (by omega) hshape).2
  have hr : c+2 ≤ guardRadix c := by unfold guardRadix; omega
  have hR : 0 < guardRadix c := by unfold guardRadix; omega
  apply Nat.le_of_mul_le_mul_right _ hR
  rw [he]
  exact Nat.mul_le_mul_left _ hr

#print axioms blockReduceMetered_additions_le
#print axioms collapseRowsMetered_eq
#print axioms blockPassMetered_eq
end GIR.Algebra.PackedInteger
