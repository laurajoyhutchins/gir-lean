import GIR.Complexity.Polynomial.PackedAllocatedBlocks

/-! A data-bounded producer for the rectangular block catalog. Binary widths
and requested counts cannot cause unary allocation beyond the input length.
The rectangular shape theorem connects the producer to the reference chunks. -/
namespace GIR.Algebra.PackedInteger
open Groundwork
open NumberedPolyTWitness

def indexedChunks (width count : Nat) (ds : List Int) : List (List Int) :=
  (List.range (min count ds.length)).map fun i => (ds.drop (i*width)).take width

abbrev ChunkInput := Nat × Nat × List Int

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def indexedChunks_numbered :
    NumberedPolyTWitness (fun p : ChunkInput => indexedChunks p.1 p.2.1 p.2.2) := by
  let indices : NumberedPolyTWitness
      (fun p : ChunkInput => List.range (min p.2.1 p.2.2.length)) :=
    range (unary_min_length id'.snd.fst id'.snd.snd)
  exact map (f := fun (p : ChunkInput) i => (p.2.2.drop (i*p.1)).take p.1)
    (by numbered_fun) indices

private theorem chunks_indexed_exact (width n fuel : Nat) (ds : List Int)
    (hw : 0 < width) (hf : n ≤ fuel) (hd : ds.length = width*n) :
    chunks width fuel ds =
      (List.range n).map (fun i => (ds.drop (i*width)).take width) := by
  induction n generalizing fuel ds with
  | zero =>
    have he : ds = [] := List.length_eq_zero_iff.mp (by simpa using hd)
    subst ds
    cases fuel <;> simp [chunks]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases ds with
      | nil => simp [Nat.mul_succ] at hd; omega
      | cons d ds =>
        have hd' : ((d::ds).drop width).length = width*n := by
          rw [List.length_drop, hd, Nat.mul_succ]
          omega
        simp only [chunks, List.splitAt_eq, List.range_succ_eq_map,
          List.map_cons, Nat.zero_mul, List.drop_zero, List.map_map]
        rw [ih fuel _ (by omega) hd']
        congr 1
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_def, List.drop_drop, Nat.succ_mul]
        rw [Nat.add_comm width (i*width)]

theorem indexedChunks_eq (width n fuel : Nat) (ds : List Int)
    (hw : 0 < width) (hf : n ≤ fuel) (hd : ds.length = width*n) :
    indexedChunks width n ds = chunks width fuel ds := by
  have hn : n ≤ ds.length := by
    rw [hd]
    exact Nat.le_mul_of_pos_left n hw
  rw [indexedChunks, Nat.min_eq_left hn, chunks_indexed_exact width n fuel ds hw hf hd]

/-- The number of blocks is computed from the supplied cell count. -/
def indexedBlockCatalog (c stride : Nat) (ds : List Int) : List (List (List Int)) :=
  (indexedChunks (guardRadix c*stride) (ds.length / (guardRadix c*stride)) ds).map
    (indexedChunks stride (guardRadix c))

abbrev PassInput := Nat × Nat × List Int

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def indexedBlockCatalog_numbered :
    NumberedPolyTWitness (fun p : PassInput => indexedBlockCatalog p.1 p.2.1 p.2.2) := by
  let blocks : NumberedPolyTWitness (fun p : PassInput =>
      indexedChunks (guardRadix p.1*p.2.1)
        (p.2.2.length / (guardRadix p.1*p.2.1)) p.2.2) :=
    comp indexedChunks_numbered (by unfold guardRadix; numbered_fun)
  exact map (f := fun (p : PassInput) block =>
      indexedChunks p.2.1 (guardRadix p.1) block)
    (comp indexedChunks_numbered (by unfold guardRadix; numbered_fun)) blocks

/-- Zero-row allocation is also charged to the existing cell list. -/
def boundedBlockPass (c stride : Nat) (ds : List Int) : List Int :=
  blockPassAllocated c ((ds.take stride).map (fun _ => 0)) (indexedBlockCatalog c stride ds)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def boundedBlockPass_numbered :
    NumberedPolyTWitness (fun p : PassInput => boundedBlockPass p.1 p.2.1 p.2.2) := by
  let zero : NumberedPolyTWitness (fun p : PassInput =>
      (p.2.2.take p.2.1).map (fun _ => (0:Int))) :=
    map (f := fun (_ : PassInput) (_ : Int) => (0:Int)) (const 0)
      (take id'.snd.fst id'.snd.snd)
  exact comp blockPassAllocated_numbered (prodMk id'.fst (prodMk zero indexedBlockCatalog_numbered))

/-- On a complete rectangular allocation the indexed producer and bounded
zero-row allocation give exactly the existing pass, including zero blocks. -/
theorem boundedBlockPass_eq (c stride n : Nat) (ds : List Int)
    (hs : 0 < stride) (hd : ds.length = (guardRadix c*stride)*n) :
    boundedBlockPass c stride ds = blockPass c stride ds := by
  have hR : 0 < guardRadix c := by unfold guardRadix; omega
  have hp := Nat.mul_pos hR hs
  have hn : n ≤ ds.length := by
    rw [hd]
    exact Nat.le_mul_of_pos_left n hp
  have hdiv : ds.length / (guardRadix c*stride) = n := by
    rw [hd, Nat.mul_comm (guardRadix c*stride) n, Nat.mul_div_cancel _ hp]
  obtain ⟨_, hblocks, _⟩ := chunks_exact (guardRadix c*stride) ds.length n ds hp hn hd
  let blocks := chunks (guardRadix c*stride) ds.length ds
  have hinner : ∀ block ∈ blocks,
      indexedChunks stride (guardRadix c) block = chunks stride (guardRadix c) block := by
    intro block hb
    exact indexedChunks_eq stride (guardRadix c) (guardRadix c) block hs le_rfl
      (by rw [hblocks block hb, Nat.mul_comm])
  have hcatalog : indexedBlockCatalog c stride ds =
      blocks.map (chunks stride (guardRadix c)) := by
    unfold indexedBlockCatalog
    rw [hdiv, indexedChunks_eq _ _ _ _ hp hn hd]
    apply List.map_congr_left
    exact hinner
  cases n with
  | zero =>
    have he : ds = [] := List.length_eq_zero_iff.mp (by simpa using hd)
    subst ds
    simp [boundedBlockPass, indexedBlockCatalog, indexedChunks, blockPassAllocated, blockPass, chunks]
  | succ n =>
    have hstride : stride ≤ ds.length := by
      rw [hd, Nat.mul_succ]
      have h := Nat.le_mul_of_pos_left stride hR
      omega
    have hzero : (ds.take stride).map (fun _ => (0:Int)) = List.replicate stride 0 := by
      rw [List.map_const', List.length_take, Nat.min_eq_left hstride]
    have hrows : ∀ rows ∈ blocks.map (chunks stride (guardRadix c)), c+1 ≤ rows.length := by
      intro rows hr
      obtain ⟨block, hb, rfl⟩ := List.mem_map.mp hr
      have hlen := (chunks_exact stride (guardRadix c) (guardRadix c) block hs le_rfl
        (by rw [hblocks block hb, Nat.mul_comm])).1
      rw [hlen]
      unfold guardRadix
      omega
    rw [boundedBlockPass, hzero, hcatalog, blockPassAllocated_eq c stride _ hrows]
    simp [blocks, blockPass, List.flatMap_map, Function.comp_def]

#print axioms boundedBlockPass_eq
#print axioms indexedChunks_eq
#print axioms indexedChunks_numbered
#print axioms indexedBlockCatalog_numbered
#print axioms boundedBlockPass_numbered
end GIR.Algebra.PackedInteger
