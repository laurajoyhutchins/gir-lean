import GIR.Algebra.PackedBlocks

namespace GIR.Algebra.PackedInteger

/-- The unconsumed suffix and completed blocks, in reverse order. -/
abbrev ChunkState := List Int × List (List Int)

/-- Split only the unconsumed suffix, never index the original input. -/
def chunkStep (width : Nat) (s : ChunkState) : ChunkState :=
  match s.1 with
  | [] => s
  | x::xs => let p := (x::xs).splitAt width; (p.2,p.1::s.2)

/-- An explicit input list bounds the number of block allocations. -/
def sequentialChunks (width : Nat) (slots : List Bool) (ds : List Int) : List (List Int) :=
  ((slots.foldl (fun s _ => chunkStep width s) (ds,[])).2).reverse

private theorem chunkFold_eq (width : Nat) (slots : List Bool) (ds : List Int)
    (acc : List (List Int)) :
    ((slots.foldl (fun s _ => chunkStep width s) (ds,acc)).2).reverse =
      acc.reverse ++ chunks width slots.length ds := by
  induction slots generalizing ds acc with
  | nil => simp [chunks]
  | cons b slots ih =>
    cases ds with
    | nil =>
      rw [List.foldl_cons]
      change ((slots.foldl (fun s _ => chunkStep width s) ([],acc)).2).reverse = _
      rw [ih]
      simp only [List.length_cons, chunks, List.append_nil]
      cases slots.length <;> simp [chunks]
    | cons d ds =>
      rw [List.foldl_cons]
      change ((slots.foldl (fun s _ => chunkStep width s) (((d::ds).splitAt width).2, ((d::ds).splitAt width).1::acc)).2).reverse = _
      rw [ih]
      simp only [chunks, List.length_cons]
      simp [List.reverse_cons, List.append_assoc]

theorem sequentialChunks_eq (width : Nat) (slots : List Bool) (ds : List Int) :
    sequentialChunks width slots ds = chunks width slots.length ds := by
  unfold sequentialChunks
  rw [chunkFold_eq]
  rfl

/-- Rectangular allocation needs no separate fuel list: one slot per
input cell suffices, and is generated only from the existing input. -/
def boundedChunks (width : Nat) (ds : List Int) : List (List Int) :=
  sequentialChunks width (ds.map fun _ => false) ds

theorem boundedChunks_eq (width : Nat) (ds : List Int) :
    boundedChunks width ds = chunks width ds.length ds := by
  simp [boundedChunks, sequentialChunks_eq]

/-- For a nonempty block, exactly the removed prefix becomes the new row. -/
theorem chunkStep_cells (width : Nat) (s : ChunkState) :
    (chunkStep width s).1.length + (chunkStep width s).2.flatten.length =
      s.1.length + s.2.flatten.length := by
  rcases s with ⟨ds, acc⟩
  cases ds with
  | nil => rfl
  | cons d ds =>
    simp [chunkStep, List.splitAt_eq, List.length_take, List.length_drop]
    omega

theorem chunkFold_cells (width : Nat) (slots : List Bool) (s : ChunkState) :
    let t := slots.foldl (fun s _ => chunkStep width s) s
    t.1.length + t.2.flatten.length = s.1.length + s.2.flatten.length := by
  induction slots generalizing s with
  | nil => rfl
  | cons b slots ih =>
    simp only [List.foldl_cons]
    rw [ih, chunkStep_cells]

/-- A chunking step only moves an existing prefix into the row catalog. -/
theorem chunkStep_content (width : Nat) (s : ChunkState) :
    (chunkStep width s).2.reverse.flatten ++ (chunkStep width s).1 =
      s.2.reverse.flatten ++ s.1 := by
  rcases s with ⟨ds, acc⟩
  cases ds with
  | nil => rfl
  | cons d ds =>
    simp [chunkStep, List.splitAt_eq, List.reverse_cons, List.flatten_append,
      List.append_assoc]

theorem chunkFold_content (width : Nat) (slots : List Bool) (s : ChunkState) :
    let t := slots.foldl (fun s _ => chunkStep width s) s
    t.2.reverse.flatten ++ t.1 = s.2.reverse.flatten ++ s.1 := by
  induction slots generalizing s with
  | nil => rfl
  | cons b slots ih =>
    simp only [List.foldl_cons]
    rw [ih, chunkStep_content]

theorem chunkStep_rows (width : Nat) (s : ChunkState) :
    (chunkStep width s).2.length ≤ s.2.length + 1 := by
  rcases s with ⟨ds, acc⟩
  cases ds <;> simp [chunkStep]

theorem chunkFold_rows (width : Nat) (slots : List Bool) (s : ChunkState) :
    (slots.foldl (fun s _ => chunkStep width s) s).2.length ≤
      s.2.length + slots.length := by
  induction slots generalizing s with
  | nil => simp
  | cons b slots ih =>
    rw [List.foldl_cons, List.length_cons]
    have h := ih (chunkStep width s)
    have h' := chunkStep_rows width s
    omega

/-- A full rectangular allocation is preserved without a routing table. -/
theorem boundedChunks_rect (width n : Nat) (ds : List Int)
    (hw : 0 < width) (hd : ds.length = width*n) :
    (boundedChunks width ds).length = n ∧
    (∀ r ∈ boundedChunks width ds, r.length = width) ∧
    (boundedChunks width ds).flatten = ds := by
  rw [boundedChunks_eq]
  exact chunks_exact width ds.length n ds hw (by
    rw [hd]; exact Nat.le_mul_of_pos_left n hw) hd

#print axioms chunkFold_content
#print axioms chunkFold_rows
#print axioms boundedChunks_rect
#print axioms sequentialChunks_eq
#print axioms chunkFold_cells

/-- Limit the number of chunking steps using existing cells, rather than a
unary allocation from the binary count. -/
def limitedChunks (width count : Nat) (ds : List Int) : List (List Int) :=
  sequentialChunks width ((ds.take count).map fun _ => false) ds

theorem limitedChunks_eq (width count : Nat) (ds : List Int) :
    limitedChunks width count ds = chunks width (min count ds.length) ds := by
  simp [limitedChunks, sequentialChunks_eq]

/-- Sequential producer of the rectangular block catalog. Each pass moves
only the unconsumed suffix. -/
def sequentialBlockCatalog (c stride : Nat) (ds : List Int) : List (List (List Int)) :=
  (boundedChunks (guardRadix c*stride) ds).map (limitedChunks stride (guardRadix c))

theorem sequentialBlockCatalog_eq (c stride n : Nat) (ds : List Int)
    (hs : 0 < stride) (hd : ds.length = (guardRadix c*stride)*n) :
    sequentialBlockCatalog c stride ds =
      (chunks (guardRadix c*stride) ds.length ds).map (chunks stride (guardRadix c)) := by
  have hR : 0 < guardRadix c := by unfold guardRadix; omega
  have hp := Nat.mul_pos hR hs
  have hn : n ≤ ds.length := by
    rw [hd]
    exact Nat.le_mul_of_pos_left n hp
  obtain ⟨_, hblocks, _⟩ := chunks_exact (guardRadix c*stride) ds.length n ds hp hn hd
  unfold sequentialBlockCatalog
  rw [boundedChunks_eq]
  apply List.map_congr_left
  intro block hb
  rw [limitedChunks_eq, Nat.min_eq_left]
  rw [hblocks block hb]
  exact Nat.le_mul_of_pos_right _ hs

#print axioms limitedChunks_eq
#print axioms sequentialBlockCatalog_eq
end GIR.Algebra.PackedInteger
