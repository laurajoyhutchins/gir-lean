import GIR.Algebra.PackedScatter

/-! Sequential saturation of radix blocks. The padded guard layout is retained
so that existing coefficient indices remain valid. -/
namespace GIR.Algebra.PackedInteger

private theorem weighted_append (w : Nat → Int) (j : Nat) (xs ys : List Int) :
    weightedDigits w j (xs ++ ys) = weightedDigits w j xs + weightedDigits w (j+xs.length) ys := by
  induction xs generalizing j with
  | nil => simp [weightedDigits]
  | cons x xs ih =>
    simp only [List.cons_append, weightedDigits, List.length_cons, ih]
    rw [show j+1+xs.length = j+(xs.length+1) by omega]
    omega

private theorem weighted_constant (v : Int) (j : Nat) (xs : List Int) :
    weightedDigits (fun _ => v) j xs = xs.sum*v := by
  induction xs generalizing j with
  | nil => simp [weightedDigits]
  | cons x xs ih => simp [weightedDigits, ih, Int.add_mul]

private theorem weighted_ext (w v : Nat → Int) (j : Nat) (xs : List Int)
    (h : ∀ i, j ≤ i → i < j+xs.length → w i = v i) :
    weightedDigits w j xs = weightedDigits v j xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp only [weightedDigits]
    rw [h j (by omega) (by simp), ih (j+1) (fun i h1 h2 => h i (by omega) (by simp only [List.length_cons]; omega))]

/-- Add equal-width rows using only consecutive traversal. -/
def mergeRows (xs ys : List Int) : List Int := List.zipWith (·+·) xs ys

theorem mergeRows_length (xs ys : List Int) (h : xs.length = ys.length) :
    (mergeRows xs ys).length = xs.length := by simp [mergeRows, List.length_zipWith, h]

theorem mergeRows_observe (w : Nat → Int) (j : Nat) (xs ys : List Int)
    (h : xs.length = ys.length) :
    weightedDigits w j (mergeRows xs ys) = weightedDigits w j xs + weightedDigits w j ys := by
  induction xs generalizing ys j with
  | nil => cases ys <;> simp_all [mergeRows, weightedDigits]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ_inj] at h
      change (x+y)*w j + weightedDigits w (j+1) (mergeRows xs ys) = _
      rw [ih (j+1) ys h, Int.add_mul]
      simp only [weightedDigits]
      omega

/-- Collapse one coordinate whose inner stride is represented by a row. -/
def collapseRows (c stride : Nat) (rows : List (List Int)) : List (List Int) :=
  let zero := List.replicate stride 0
  rows.take (c+1) ++ [(rows.drop (c+1)).foldl mergeRows zero] ++ List.replicate (c+1) zero

private theorem foldRows_length (stride : Nat) (rows : List (List Int)) (acc : List Int)
    (ha : acc.length = stride) (hr : ∀ r ∈ rows, r.length = stride) :
    (rows.foldl mergeRows acc).length = stride := by
  induction rows generalizing acc with
  | nil => exact ha
  | cons r rs ih =>
    rw [List.foldl_cons]
    exact ih _ (by rw [mergeRows_length _ _ (ha.trans (hr r (by simp)).symm), ha])
      (fun r h => hr r (by simp [h]))

private theorem foldRows_observe (w : Nat → Int) (j stride : Nat)
    (rows : List (List Int)) (acc : List Int) (ha : acc.length = stride)
    (hr : ∀ r ∈ rows, r.length = stride) :
    weightedDigits w j (rows.foldl mergeRows acc) =
      weightedDigits w j acc + (rows.map (weightedDigits w j)).sum := by
  induction rows generalizing acc with
  | nil => simp
  | cons r rs ih =>
    have he := ha.trans (hr r (by simp)).symm
    rw [List.foldl_cons, ih _ (by rw [mergeRows_length _ _ he, ha])
      (fun r h => hr r (by simp [h])), mergeRows_observe _ _ _ _ he]
    simp [Int.add_assoc]

theorem collapseRows_length (c stride : Nat) (rows : List (List Int))
    (h : rows.length = guardRadix c) : (collapseRows c stride rows).length = guardRadix c := by
  unfold guardRadix at h ⊢
  simp only [collapseRows, List.length_append, List.length_take, List.length_cons, List.length_nil, List.length_replicate, h]
  rw [Nat.min_eq_left (by omega)]
  omega

theorem collapseRows_rowLength (c stride : Nat) (rows : List (List Int))
    (h : ∀ r ∈ rows, r.length = stride) :
    ∀ r ∈ collapseRows c stride rows, r.length = stride := by
  intro r hr
  simp only [collapseRows, List.mem_append, List.mem_singleton] at hr
  rcases hr with (ht | rfl) | hz
  · exact h r (List.mem_of_mem_take ht)
  · apply foldRows_length _ _ _ (by simp)
    intro r hr
    exact h r (List.mem_of_mem_drop hr)
  · have he := List.eq_of_mem_replicate hz
    simp [he]

/-- Observe both the outer radix coordinate and the inner row coordinate. -/
def observeRows (w : Nat → Nat → Int) : Nat → List (List Int) → Int
  | _, [] => 0
  | j, r::rs => weightedDigits (w j) 0 r + observeRows w (j+1) rs

private theorem observeRows_append (w : Nat → Nat → Int) (j : Nat) (xs ys : List (List Int)) :
    observeRows w j (xs ++ ys) = observeRows w j xs + observeRows w (j+xs.length) ys := by
  induction xs generalizing j with
  | nil => simp [observeRows]
  | cons r rs ih =>
    simp only [List.cons_append, observeRows, List.length_cons, ih]
    rw [show j+1+rs.length = j+(rs.length+1) by omega]
    omega

private theorem observeRows_ext (w v : Nat → Nat → Int) (j : Nat) (rs : List (List Int))
    (h : ∀ i, j ≤ i → i < j+rs.length → w i = v i) : observeRows w j rs = observeRows v j rs := by
  induction rs generalizing j with
  | nil => rfl
  | cons r rs ih =>
    simp only [observeRows]
    rw [h j (by omega) (by simp), ih (j+1) (fun i h1 h2 => h i (by omega) (by simp only [List.length_cons]; omega))]

private theorem observeRows_const (w : Nat → Int) (j : Nat) (rs : List (List Int)) :
    observeRows (fun _ => w) j rs = (rs.map (weightedDigits w 0)).sum := by
  induction rs generalizing j with
  | nil => rfl
  | cons r rs ih => simp [observeRows, ih]

private theorem observeRows_zeros (w : Nat → Nat → Int) (j n stride : Nat) :
    observeRows w j (List.replicate n (List.replicate stride 0)) = 0 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, observeRows, weightedDigits_zeros, ih]

/-- Every output coordinate is exactly the sum of all input coordinates
having the same saturated outer digit and unchanged inner coordinate. -/
theorem collapseRows_weighted (c stride : Nat) (rows : List (List Int))
    (w : Nat → Nat → Int) (h : rows.length = guardRadix c)
    (hr : ∀ r ∈ rows, r.length = stride) :
    observeRows w 0 (collapseRows c stride rows) =
      observeRows (fun i => w (min (c+1) i)) 0 rows := by
  have hlow : (rows.take (c+1)).length = c+1 := by
    rw [List.length_take, h, guardRadix, Nat.min_eq_left (by omega)]
  have split := observeRows_append (fun i => w (min (c+1) i)) 0 (rows.take (c+1)) (rows.drop (c+1))
  rw [List.take_append_drop] at split
  rw [split]
  simp only [collapseRows, observeRows_append, hlow, Nat.zero_add, observeRows, observeRows_zeros, Int.add_zero]
  congr 1
  · apply observeRows_ext
    intro i _ hi
    rw [hlow] at hi
    rw [Nat.min_eq_right (by omega)]
  · rw [foldRows_observe (w (c+1)) 0 stride _ _ (by simp) (fun r hm => hr r (List.mem_of_mem_drop hm)), weightedDigits_zeros, Int.zero_add]
    rw [show observeRows (fun i => w (min (c+1) i)) (c+1) (rows.drop (c+1)) =
          observeRows (fun _ => w (c+1)) (c+1) (rows.drop (c+1)) from
          observeRows_ext _ _ _ _ (fun i hi _ => by rw [Nat.min_eq_left hi])]
    rw [observeRows_const]

private theorem weighted_shift (w : Nat → Int) (j k : Nat) (ds : List Int) :
    weightedDigits w (j+k) ds = weightedDigits (fun i => w (j+i)) k ds := by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih =>
    simp only [weightedDigits]
    rw [show j+k+1 = j+(k+1) by omega, ih]

/-- Row-major flattening agrees with a two-coordinate observation. -/
theorem flatten_observe (stride j : Nat) (rows : List (List Int)) (w : Nat → Int)
    (h : ∀ r ∈ rows, r.length = stride) :
    weightedDigits w j rows.flatten =
      observeRows (fun i k => w (j+i*stride+k)) 0 rows := by
  have gen : ∀ (rows : List (List Int)) (i : Nat),
      (∀ r ∈ rows, r.length = stride) →
      weightedDigits w (j+i*stride) rows.flatten = observeRows (fun i k => w (j+i*stride+k)) i rows := by
    intro rs i hr
    induction rs generalizing i with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatten_cons, weighted_append, observeRows]
      rw [hr r (by simp), show j+i*stride+stride = j+(i+1)*stride by rw [Nat.add_mul]; omega,
        ih (i+1) (fun r hm => hr r (by simp [hm]))]
      congr 1
      simpa using weighted_shift w (j+i*stride) 0 r
  simpa using gen rows 0 h

/-- Sequential chunking. Explicit fuel bounds the number of blocks; empty
input stops immediately, including when the allocation is zero. -/
def chunks (width : Nat) : Nat → List Int → List (List Int)
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, x::xs =>
    let p := (x::xs).splitAt width
    p.1 :: chunks width fuel p.2

/-- Exact chunk shape and reconstruction for a complete rectangular input. -/
theorem chunks_exact (width fuel n : Nat) (ds : List Int) (hw : 0 < width)
    (hf : n ≤ fuel) (hd : ds.length = width*n) :
    (chunks width fuel ds).length = n ∧
    (∀ r ∈ chunks width fuel ds, r.length = width) ∧
    (chunks width fuel ds).flatten = ds := by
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
        have hh : width ≤ (d::ds).length := by rw [hd, Nat.mul_succ]; omega
        have ht : ((d::ds).take width).length = width := by rw [List.length_take, Nat.min_eq_left hh]
        have hd' : ((d::ds).drop width).length = width*n := by
          rw [List.length_drop, hd, Nat.mul_succ]; omega
        obtain ⟨hl,hr,hflat⟩ := ih fuel ((d::ds).drop width) (by omega) hd'
        simp only [chunks, List.splitAt_eq, List.length_cons, hl, List.mem_cons, List.flatten_cons, hflat, List.take_append_drop]
        exact ⟨True.intro, fun r hm => hm.elim (fun he => he ▸ ht) (hr r), True.intro⟩

private theorem flatten_length_rows (width : Nat) (rs : List (List Int))
    (h : ∀ r ∈ rs, r.length = width) : rs.flatten.length = width*rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, h r (by simp),
      ih (fun r hm => h r (by simp [hm])), Nat.mul_succ]
    omega

/-- A flattened complete radix block preserves its length and pushes every
observation through coordinatewise saturation. -/
theorem collapseBlock_observe (c stride j : Nat) (block : List Int) (w : Nat → Int)
    (hs : 0 < stride) (hb : block.length = guardRadix c * stride) :
    let rows := chunks stride (guardRadix c) block
    let out := (collapseRows c stride rows).flatten
    out.length = block.length ∧
    weightedDigits w j out =
      observeRows (fun i k => w (j+min (c+1) i*stride+k)) 0 rows := by
  dsimp only
  obtain ⟨hn,hr,_⟩ := chunks_exact stride (guardRadix c) (guardRadix c) block hs (by omega)
    (by rw [hb, Nat.mul_comm])
  constructor
  · rw [flatten_length_rows _ _ (collapseRows_rowLength _ _ _ hr), collapseRows_length _ _ _ hn, hb, Nat.mul_comm]
  · rw [flatten_observe _ _ _ _ (collapseRows_rowLength _ _ _ hr), collapseRows_weighted _ _ _ _ hn hr]

/-- The index transformation performed by one coordinate pass. -/
def axisTarget (c stride i : Nat) : Nat :=
  (i/stride/guardRadix c * guardRadix c + min (c+1) (i/stride%guardRadix c))*stride + i%stride

private theorem axisTarget_block (c stride b i k : Nat) (hs : 0 < stride)
    (hi : i < guardRadix c) (hk : k < stride) :
    axisTarget c stride (b*(guardRadix c*stride)+i*stride+k) =
      b*(guardRadix c*stride)+min (c+1) i*stride+k := by
  have he : b*(guardRadix c*stride)+i*stride+k = stride*(guardRadix c*b+i)+k := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm stride i]
    congr 2
    ac_rfl
  have hR : 0 < guardRadix c := by unfold guardRadix; omega
  rw [he, axisTarget]
  simp only [Nat.mul_add_div hs, Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk,
    Nat.mul_add_div hR, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_mul]
  congr 2
  ac_rfl

private theorem observeRows_congr (w v : Nat → Nat → Int) (j stride : Nat) (rows : List (List Int))
    (hr : ∀ r ∈ rows, r.length = stride)
    (h : ∀ i k, j ≤ i → i < j+rows.length → k < stride → w i k = v i k) :
    observeRows w j rows = observeRows v j rows := by
  induction rows generalizing j with
  | nil => rfl
  | cons r rs ih =>
    simp only [observeRows]
    rw [weighted_ext (w j) (v j) 0 r (fun k _ hk => h j k (by omega) (by simp) (by simpa [hr r (by simp)] using hk)),
      ih (j+1) (fun r hm => hr r (by simp [hm])) (fun i k hi hj hk => h i k (by omega) (by simp only [List.length_cons]; omega) hk)]

private theorem collapseBlock_target (c stride b : Nat) (block : List Int) (w : Nat → Int)
    (hs : 0 < stride) (hb : block.length = guardRadix c*stride) :
    let j := b*(guardRadix c*stride)
    let out := (collapseRows c stride (chunks stride (guardRadix c) block)).flatten
    out.length = block.length ∧ weightedDigits w j out = weightedDigits (w ∘ axisTarget c stride) j block := by
  dsimp only
  obtain ⟨hn,hr,hflat⟩ := chunks_exact stride (guardRadix c) (guardRadix c) block hs (by omega) (by rw [hb, Nat.mul_comm])
  obtain ⟨hl,ho⟩ := collapseBlock_observe c stride (b*(guardRadix c*stride)) block w hs hb
  refine ⟨hl,?_⟩
  rw [ho]
  have hh := flatten_observe stride (b*(guardRadix c*stride)) _ (w ∘ axisTarget c stride) hr
  rw [hflat] at hh
  rw [hh]
  apply observeRows_congr _ _ _ stride _ hr
  intro i k _ hi hk
  simp only [Nat.zero_add, hn] at hi
  change _ = w (axisTarget c stride _)
  rw [axisTarget_block c stride b i k hs hi hk]

/-- One sequential pass, keeping all indices in the original guard layout. -/
def blockPass (c stride : Nat) (ds : List Int) : List Int :=
  (chunks (guardRadix c * stride) ds.length ds).flatMap fun block =>
    (collapseRows c stride (chunks stride (guardRadix c) block)).flatten

private theorem blockPass_rows (c stride b : Nat) (rows : List (List Int)) (w : Nat → Int)
    (hs : 0 < stride) (hr : ∀ r ∈ rows, r.length = guardRadix c*stride) :
    let out := rows.flatMap fun block => (collapseRows c stride (chunks stride (guardRadix c) block)).flatten
    out.length = rows.flatten.length ∧
      weightedDigits w (b*(guardRadix c*stride)) out =
        weightedDigits (w ∘ axisTarget c stride) (b*(guardRadix c*stride)) rows.flatten := by
  induction rows generalizing b with
  | nil => simp [weightedDigits]
  | cons r rs ih =>
    have hlen := hr r (by simp)
    obtain ⟨hl,ho⟩ := collapseBlock_target c stride b r w hs hlen
    obtain ⟨ht,hv⟩ := ih (b+1) (fun r hm => hr r (by simp [hm]))
    simp only [List.flatMap_cons, List.flatten_cons, List.length_append, weighted_append]
    rw [hl, ht, ho, hlen, show b*(guardRadix c*stride)+guardRadix c*stride = (b+1)*(guardRadix c*stride) by rw [Nat.add_mul]; simp]
    exact ⟨rfl, by rw [hv]⟩

/-- Complete pass exactness for any rectangular allocation. -/
theorem blockPass_observe (c stride n : Nat) (ds : List Int) (w : Nat → Int)
    (hs : 0 < stride) (hd : ds.length = (guardRadix c*stride)*n) :
    (blockPass c stride ds).length = ds.length ∧
      weightedDigits w 0 (blockPass c stride ds) = weightedDigits (w ∘ axisTarget c stride) 0 ds := by
  have hR : 0 < guardRadix c := by unfold guardRadix; omega
  have hp : 0 < guardRadix c*stride := Nat.mul_pos hR hs
  have hn : n ≤ ds.length := by rw [hd]; exact Nat.le_mul_of_pos_left n hp
  obtain ⟨_,hr,hflat⟩ := chunks_exact (guardRadix c*stride) ds.length n ds hp hn hd
  have h := blockPass_rows c stride 0 _ w hs hr
  simpa [blockPass, hflat] using h

/-- Low-to-high passes; active coordinate is never saturated. -/
def blockReduceFrom (c : Nat) : Nat → List Bool → List Int → List Int
  | _, [], ds => ds
  | stride, _::axes, ds => blockReduceFrom c (stride*guardRadix c) axes (blockPass c stride ds)

def blockReduce (c : Nat) (axes : List Bool) (ds : List Int) : List Int :=
  blockReduceFrom c 1 axes ds

/-- The corresponding index transformation, used only as a specification. -/
def rankPasses (c : Nat) : Nat → List Bool → Nat → Nat
  | _, [], i => i
  | stride, _::axes, i => rankPasses c (stride*guardRadix c) axes (axisTarget c stride i)

theorem blockReduceFrom_observe (c stride : Nat) (axes : List Bool) (ds : List Int) (w : Nat → Int)
    (hs : 0 < stride) (hd : ds.length = stride*guardRadix c^axes.length*(c+1)) :
    (blockReduceFrom c stride axes ds).length = ds.length ∧
      weightedDigits w 0 (blockReduceFrom c stride axes ds) =
      weightedDigits (w ∘ rankPasses c stride axes) 0 ds := by
  induction axes generalizing stride ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons x axes ih =>
    have hR : 0 < guardRadix c := by unfold guardRadix; omega
    have hd' : ds.length = (guardRadix c*stride)*(guardRadix c^axes.length*(c+1)) := by
      rw [hd, List.length_cons, Nat.pow_succ]
      ac_rfl
    obtain ⟨hl,ho⟩ := blockPass_observe c stride _ ds (w ∘ rankPasses c (stride*guardRadix c) axes) hs hd'
    obtain ⟨hl',ho'⟩ := ih (stride*guardRadix c) (blockPass c stride ds) (Nat.mul_pos hs hR) (by
      rw [hl, hd, List.length_cons, Nat.pow_succ]; ac_rfl)
    simp only [blockReduceFrom]
    exact ⟨hl'.trans hl, ho'.trans ho⟩

private theorem axisTarget_scale (c stride q r : Nat) (hs : 0 < stride) (hr : r < guardRadix c) :
    axisTarget c (guardRadix c*stride) (guardRadix c*q+r) =
      guardRadix c*axisTarget c stride q+r := by
  have hR : 0 < guardRadix c := by unfold guardRadix; omega
  have hd : (guardRadix c*q+r)/(guardRadix c*stride) = q/stride := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_add_div hR, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hm : (guardRadix c*q+r)%(guardRadix c*stride) = guardRadix c*(q%stride)+r := by
    have hq := Nat.div_add_mod q stride
    have hq' : guardRadix c*q+r = (guardRadix c*stride)*(q/stride)+(guardRadix c*(q%stride)+r) := by
      calc
        guardRadix c*q+r = guardRadix c*(stride*(q/stride)+q%stride)+r := by rw [hq]
        _ = _ := by rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] <;> ac_rfl
    rw [hq', Nat.mul_add_mod, Nat.mod_eq_of_lt]
    have ht := Nat.mod_lt q hs
    have ht' := Nat.mul_le_mul_left (guardRadix c) (show q%stride+1 ≤ stride by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht'
    omega
  unfold axisTarget
  rw [hd, hm, Nat.mul_add]
  ac_rfl

private theorem axisTarget_one (c i : Nat) : axisTarget c 1 i = guardRadix c*(i/guardRadix c)+min (c+1) (i%guardRadix c) := by
  simp [axisTarget, Nat.mul_comm, Nat.mod_one]

private theorem rankPasses_scale (c stride : Nat) (axes : List Bool) (q r : Nat)
    (hs : 0 < stride) (hr : r < guardRadix c) :
    rankPasses c (guardRadix c*stride) axes (guardRadix c*q+r) =
      guardRadix c*rankPasses c stride axes q+r := by
  induction axes generalizing stride q with
  | nil => rfl
  | cons x axes ih =>
    simp only [rankPasses]
    rw [axisTarget_scale _ _ _ _ hs hr, Nat.mul_assoc]
    exact ih (stride*guardRadix c) (axisTarget c stride q) (Nat.mul_pos hs (by unfold guardRadix; omega))

def saturatedRank (c : Nat) : Nat → Nat → Nat
  | 0, i => i
  | a+1, i => guardRadix c*saturatedRank c a (i/guardRadix c)+min (c+1) (i%guardRadix c)

theorem rankPasses_saturatedRank (c : Nat) (axes : List Bool) (i : Nat) :
    rankPasses c 1 axes i = saturatedRank c axes.length i := by
  induction axes generalizing i with
  | nil => rfl
  | cons x axes ih =>
    simp only [rankPasses, List.length_cons, saturatedRank, Nat.one_mul, axisTarget_one]
    have hr : min (c+1) (i%guardRadix c) < guardRadix c := by
      unfold guardRadix; omega
    have h := rankPasses_scale c 1 axes (i/guardRadix c) (min (c+1) (i%guardRadix c)) (by omega) hr
    rw [Nat.mul_one] at h
    rw [h, ih]

private theorem guardRankTarget_some_eq (c a i k : Nat)
    (h : guardRankTarget c a i = some k) : k = saturatedRank c a i := by
  induction a generalizing i k with
  | zero =>
    rw [guardRankTarget_zero] at h
    split at h
    · simpa [saturatedRank] using h.symm
    · contradiction
  | succ a ih =>
    rw [guardRankTarget_succ] at h
    cases ht : guardRankTarget c a (i/guardRadix c) with
    | none => simp [ht] at h
    | some t =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      rw [← h, saturatedRank, ih _ _ ht]

theorem guardRankTarget_saturated (c a i : Nat) (hi : i < guardCells c a) :
    guardRankTarget c a i = some (saturatedRank c a i) := by
  cases h : guardRankTarget c a i with
  | none => have := (guardRankTarget_none_iff c a i).mp h; omega
  | some k => rw [guardRankTarget_some_eq c a i k h]

private theorem weighted_select (j n : Nat) (ds : List Int) :
    weightedDigits (fun i => if i = j+n then 1 else 0) j ds = ds[n]?.getD 0 := by
  induction ds generalizing j n with
  | nil => simp [weightedDigits]
  | cons d ds ih =>
    cases n with
    | zero =>
      simp only [Nat.add_zero, weightedDigits, ite_true, Int.mul_one, List.getElem?_cons_zero, Option.getD_some]
      have h := weighted_ext (fun i => if i = j then 1 else 0) (fun _ => 0) (j+1) ds (fun i hi _ => ite_eq_right (by omega))
      rw [h, weighted_constant, Int.mul_zero, Int.add_zero]
    | succ n =>
      simp only [weightedDigits, List.getElem?_cons_succ]
      rw [ite_eq_right (show j ≠ j+(n+1) by omega), Int.mul_zero, Int.zero_add,
        show j+(n+1) = j+1+n by omega, ih]

/-- The full sequential reduction equals the old indexed scatter on its
complete guarded allocation, coefficient by coefficient. -/
theorem blockReduce_eq (c : Nat) (axes : List Bool) (ds : List Int)
    (hd : ds.length = guardCells c axes.length) :
    blockReduce c axes ds = (guardFold c axes.length ds).toList := by
  have shape : ds.length = 1*guardRadix c^axes.length*(c+1) := by
    simpa [guardCells, cells] using hd
  have hl := (blockReduceFrom_observe c 1 axes ds (fun _ => 0) (by omega) shape).1
  apply List.ext_getElem (by simpa [blockReduce, hd] using hl)
  intro k h1 h2
  have hk : k < guardCells c axes.length := by simpa [blockReduce, hl, hd] using h1
  let w : Nat → Int := fun i => if i=k then 1 else 0
  have h := (blockReduceFrom_observe c 1 axes ds w (by omega) shape).2
  change weightedDigits w 0 (blockReduce c axes ds) = _ at h
  have he : weightedDigits (w ∘ rankPasses c 1 axes) 0 ds =
      weightedDigits (fun i => if guardRankTarget c axes.length i = some k then 1 else 0) 0 ds := by
    apply weighted_ext
    intro i _ hi
    rw [Nat.zero_add, hd] at hi
    simp [w, rankPasses_saturatedRank, guardRankTarget_saturated c axes.length i hi]
  rw [he, ← guardFold_read c axes.length ds k hk] at h
  have hsel := weighted_select 0 k (blockReduce c axes ds)
  simp only [Nat.zero_add] at hsel
  change weightedDigits w 0 (blockReduce c axes ds) = _ at hsel
  rw [hsel, List.getElem?_eq_getElem h1, Option.getD_some, guardRead, ← Array.getElem?_toList,
    List.getElem?_eq_getElem h2, Option.getD_some] at h
  exact h

/-- Sequential replacement for the allocated packed product. -/
def blockGuardProduct (c h : Nat) (axes slots : List Bool) (xs ys : List Int) : List Int :=
  blockReduce c axes (foldPackedProduct h slots xs ys)

private theorem unpack_size (H : Int) (n : Nat) (z : Int) :
    (unpack H n z).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [unpack, ih]

theorem blockGuardProduct_eq (c h : Nat) (axes slots : List Bool) (xs ys : List Int)
    (hslots : slots.length = guardCells c axes.length) :
    blockGuardProduct c h axes slots xs ys =
      allocatedGuardProduct c h axes slots xs ys (List.replicate (guardCells c axes.length) 0) := by
  unfold blockGuardProduct allocatedGuardProduct
  rw [blockReduce_eq, routeScatter_eq]
  rw [foldPackedProduct_eq, packedProduct, unpack_size, hslots]

#print axioms blockPass_observe
#print axioms blockReduce_eq
#print axioms blockGuardProduct_eq

/-- Explicit zero row and existing row slots bound the collapse allocation. -/
abbrev BlockInput := Nat × (List Int × List (List Int))
def collapseAllocated (p : BlockInput) : List (List Int) :=
  let low := p.2.2.take p.1
  low ++ [(p.2.2.drop p.1).foldl (List.zipWith (·+·)) p.2.1] ++ low.map (fun _ => p.2.1)

theorem collapseAllocated_eq (c stride : Nat) (rows : List (List Int))
    (h : c+1 ≤ rows.length) :
    collapseAllocated (c+1, List.replicate stride 0, rows) = collapseRows c stride rows := by
  unfold collapseAllocated collapseRows mergeRows
  simp [List.map_const', Nat.min_eq_left h]

#print axioms collapseAllocated_eq
end GIR.Algebra.PackedInteger
