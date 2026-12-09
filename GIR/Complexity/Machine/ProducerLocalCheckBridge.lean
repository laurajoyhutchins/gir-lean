import GIR.Complexity.Machine.ProducerLocalCheckRow
import GIR.Geography.PreparedView

/-! Exact logical alignment of the physical reverse block/key scan with
the original source localChecks. Equal lengths are essential: neither
the reverse zip nor a vector check may silently truncate. -/
namespace GIR.Complexity.ProducerLocalCheckBridge
open GIR.Geography GIR.RobustRetrieval
open ProducerLocalCheckSpec ProducerLocalCheckLoop

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

theorem zipRev (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    xs.reverse.zip ys.reverse = (xs.zip ys).reverse := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := by simpa using h.symm
    subst ys
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hh : xs.length = ys.length := by simpa using h
      simp only [List.reverse_cons,List.zip_cons_cons]
      rw [List.zip_append (by simpa using hh),ih ys hh]
      rfl

def triAll (p : α → β → γ → Bool) (xs : List α) (ys : List β) (zs : List γ) : Bool :=
  (xs.zip (ys.zip zs)).all (fun (x,y,z) => p x y z)

theorem triAll_rev (p : α → β → γ → Bool) (xs : List α) (ys : List β) (zs : List γ)
    (hy : ys.length = xs.length) (hz : zs.length = xs.length) :
    triAll p xs.reverse ys.reverse zs.reverse = triAll p xs ys zs := by
  unfold triAll
  rw [zipRev ys zs (hy.trans hz.symm),zipRev xs (ys.zip zs) (by simp [List.length_zip,hy,hz]),List.all_reverse]

theorem triAll_append (p : α → β → γ → Bool) (xs xs' : List α) (ys ys' : List β) (zs zs' : List γ)
    (hy : ys.length = xs.length) (hz : zs.length = xs.length) :
    triAll p (xs++xs') (ys++ys') (zs++zs') = (triAll p xs ys zs && triAll p xs' ys' zs') := by
  unfold triAll
  rw [List.zip_append (hy.trans hz.symm),List.zip_append (by simp [List.length_zip,hy,hz]),List.all_append]

def chunks (width : Nat) : Nat → List β → List (List β)
  | 0,_ => []
  | n+1,xs => xs.take width :: chunks width n (xs.drop width)

theorem chunks_length (w n : Nat) (xs : List β) : (chunks w n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [chunks, ih]

theorem chunks_map (f : β → γ) (w n : Nat) (xs : List β) :
    chunks w n (xs.map f) = (chunks w n xs).map (List.map f) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [chunks, List.map_cons, ← List.map_take, ← List.map_drop, ih]

theorem triAll_chunks {δ : Type} (p : α → β → γ → Bool) (build : δ → List α) (w : Nat)
    (bs : List δ) (ys : List β) (zs : List γ)
    (hbuild : ∀ b ∈ bs, (build b).length = w)
    (hy : ys.length = bs.length*w) (hz : zs.length = bs.length*w) :
    triAll p (bs.flatMap build) ys zs =
      triAll (fun b y z => triAll p (build b) y z) bs (chunks w bs.length ys) (chunks w bs.length zs) := by
  induction bs generalizing ys zs with
  | nil => rfl
  | cons b bs ih =>
    have hb := hbuild b (by simp)
    have hy' : (ys.take w).length = w := by
      simp only [List.length_cons,Nat.succ_mul] at hy
      rw [List.length_take,Nat.min_eq_left (by omega)]
    have hz' : (zs.take w).length = w := by
      simp only [List.length_cons,Nat.succ_mul] at hz
      rw [List.length_take,Nat.min_eq_left (by omega)]
    have hyt : (ys.drop w).length = bs.length*w := by
      simp only [List.length_drop]; simp only [List.length_cons,Nat.succ_mul] at hy; omega
    have hzt : (zs.drop w).length = bs.length*w := by
      simp only [List.length_drop]; simp only [List.length_cons,Nat.succ_mul] at hz; omega
    calc
      _ = triAll p (build b ++ bs.flatMap build) (ys.take w ++ ys.drop w) (zs.take w ++ zs.drop w) := by
        rw [List.take_append_drop,List.take_append_drop,List.flatMap_cons]
      _ = _ := by
        rw [triAll_append p _ _ _ _ _ _ (hy'.trans hb.symm) (hz'.trans hb.symm)]
        rw [ih _ _ (fun b hb => hbuild b (by simp [hb])) hyt hzt]
        rfl

theorem triAll_index {δ ε ζ : Type} [Inhabited ε] [Inhabited ζ]
    (p : δ → ε → ζ → Bool) (bs : List δ) (es : List ε) (gs : List ζ)
    (he : es.length = bs.length) (hg : gs.length = bs.length) :
    triAll p bs es gs = bs.zipIdx.all (fun (b,i) => p b es[i]! gs[i]!) := by
  have h : bs.zip (es.zip gs) = bs.zipIdx.map (fun (b,i) => (b,es[i]!,gs[i]!)) := by
    apply List.ext_getElem
    · simp [List.length_zip,he,hg]
    · intro i h1 h2
      have hi : i < bs.length := by simpa [List.length_zip,he,hg] using h1
      rw [List.getElem_zip,List.getElem_zip,List.getElem_map,List.getElem_zipIdx]
      simp only [Nat.zero_add]
      rw [getElem!_pos es i (by omega),getElem!_pos gs i (by omega)]
  unfold triAll
  rw [h,List.all_map]
  rfl

theorem chunks_width (w n : Nat) (xs : List β) (h : xs.length = n*w) :
    ∀ b ∈ chunks w n xs, b.length = w := by
  induction n generalizing xs with
  | zero => simp [chunks]
  | succ n ih =>
    intro b hb
    simp only [chunks,List.mem_cons] at hb
    simp only [Nat.succ_mul] at h
    rcases hb with rfl|hb
    · rw [List.length_take,Nat.min_eq_left (by omega)]
    · exact ih _ (by rw [List.length_drop]; omega) _ hb

theorem triAll_congr_mem (p q : α → β → γ → Bool) (xs : List α) (ys : List β) (zs : List γ)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ zs, p x y z = q x y z) :
    triAll p xs ys zs = triAll q xs ys zs := by
  induction xs generalizing ys zs with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      cases zs with
      | nil => rfl
      | cons z zs =>
        change (p x y z && triAll p xs ys zs) = (q x y z && triAll q xs ys zs)
        rw [h x (by simp) y (by simp) z (by simp),ih ys zs]
        intro a ha b hb c hc
        exact h a (by simp [ha]) b (by simp [hb]) c (by simp [hc])

def blockPass (xs : List Bool) (keys : List Mask) (axis color : Nat)
    (b : List Slot) (es gs : List Nat) : Bool :=
  triAll (rowPass xs) (keys.map (fun u => row b u axis color)) es gs

def sourceBlock (xs : List Bool) (keys : List Mask) (axis color : Nat)
    (b : List Slot) (es gs : List Int) : Bool :=
  match b.head? with
  | none => true
  | some s =>
    (color != s.labels.1[axis]! ||
      hintVector keys b (fun j => xs[j]!) (fun t => !t.mask[axis]!) == gs) &&
    (color != s.labels.2[axis]! ||
      List.zipWith (·+·) gs (hintVector keys b (fun j => xs[j]!) (fun t => t.mask[axis]!)) == es)

private theorem natCheck_eq (xs : List Bool) (b : List Slot) (u : Mask)
    (axis : Nat) (l r : Bool) (e g : Nat) :
    ProducerLocalCheckPair.passed xs (ids b u axis false) (ids b u axis true) e g l r =
      keyCheck b u axis l r (Int.ofNat e) (Int.ofNat g) (fun j => xs[j]!) := by
  unfold ProducerLocalCheckPair.passed ProducerLocalCheckPair.count keyCheck tally
  cases l <;> cases r <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

private theorem nonemptyBlock_eq (xs : List Bool) (keys : List Mask) (b : List Slot)
    (axis color : Nat) (s : Slot) (hs : b.head? = some s) (es gs : List Nat) :
    blockPass xs keys axis color b es gs =
      blockCheck keys b axis (color == s.labels.1[axis]!) (color == s.labels.2[axis]!)
        (es.map Int.ofNat) (gs.map Int.ofNat) (fun j => xs[j]!) := by
  induction keys generalizing es gs with
  | nil => rfl
  | cons u keys ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      cases gs with
      | nil => rfl
      | cons g gs =>
        change (rowPass xs (row b u axis color) e g && blockPass xs keys axis color b es gs) =
          (keyCheck b u axis (color == s.labels.1[axis]!) (color == s.labels.2[axis]!)
            (Int.ofNat e) (Int.ofNat g) (fun j => xs[j]!) &&
            blockCheck keys b axis (color == s.labels.1[axis]!) (color == s.labels.2[axis]!)
              (es.map Int.ofNat) (gs.map Int.ofNat) (fun j => xs[j]!))
        rw [ih]
        unfold rowPass row
        rw [hs]
        exact congrArg (fun z => z && blockCheck keys b axis (color == s.labels.1[axis]!)
          (color == s.labels.2[axis]!) (es.map Int.ofNat) (gs.map Int.ofNat) (fun j => xs[j]!))
          (natCheck_eq xs b u axis _ _ e g)

private theorem emptyBlock_pass (xs : List Bool) (keys : List Mask) (axis color : Nat)
    (es gs : List Nat) : blockPass xs keys axis color [] es gs = true := by
  induction keys generalizing es gs with
  | nil => rfl
  | cons u keys ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      cases gs with
      | nil => rfl
      | cons g gs =>
        change (rowPass xs (row [] u axis color) e g && blockPass xs keys axis color [] es gs) = true
        simpa [rowPass,row,ProducerLocalCheckPair.passed] using ih es gs

theorem blockPass_eq (xs : List Bool) (keys : List Mask) (axis color : Nat)
    (b : List Slot) (es gs : List Nat)
    (he : es.length = keys.length) (hg : gs.length = keys.length) :
    blockPass xs keys axis color b es gs =
      sourceBlock xs keys axis color b (es.map Int.ofNat) (gs.map Int.ofNat) := by
  cases b with
  | nil => exact emptyBlock_pass xs keys axis color es gs
  | cons s bs =>
    rw [nonemptyBlock_eq xs keys (s::bs) axis color s rfl]
    rw [blockCheck_eq _ _ _ _ _ _ _ _ (by simpa using he) (by simpa using hg)]
    rfl

private theorem unpack_chunks (w n : Nat) (xs : List Nat) :
    unpack w n (xs.map Int.ofNat) = (chunks w n xs).map (List.map Int.ofNat) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [unpack,chunks,List.map_cons,← List.map_take,← List.map_drop,ih]

private theorem triAll_map_args {δ ε ζ : Type} (p : α → ε → ζ → Bool)
    (f : β → ε) (g : γ → ζ) (xs : List α) (es : List β) (gs : List γ) :
    triAll (fun x e g' => p x (f e) (g g')) xs es gs =
      triAll p xs (es.map f) (gs.map g) := by
  induction xs generalizing es gs with
  | nil => rfl
  | cons x xs ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      cases gs with
      | nil => rfl
      | cons g' gs =>
        change (p x (f e) (g g') && triAll (fun x e g' => p x (f e) (g g')) xs es gs) = _
        rw [ih]
        rfl

/-- Exact original check, with natural digits in source enumeration
order and the physical scan consuming their reverse. The dense truth
word is the actual one passed to the arithmetic branch. -/
theorem prepared_allPass_eq (p : Prepared) (xs : List Bool) (axis color : Nat)
    (eta gamma : List Nat) (he : eta.length = p.blocks.length*p.keys.length)
    (hg : gamma.length = p.blocks.length*p.keys.length) :
    allPass xs (rows p axis color) eta.reverse gamma.reverse =
      localChecks p (unpack p.keys.length p.blocks.length (eta.map Int.ofNat))
        (unpack p.keys.length p.blocks.length (gamma.map Int.ofNat)) axis color (fun j => xs[j]!) := by
  let build := fun b : List Slot => p.keys.map (fun u => row b u axis color)
  have hlen : (p.blocks.flatMap build).length = p.blocks.length*p.keys.length := by
    have h := rows_length p axis color
    simpa [rows,build] using h
  change triAll (rowPass xs) (p.blocks.flatMap build).reverse eta.reverse gamma.reverse = _
  rw [triAll_rev _ _ _ _ (he.trans hlen.symm) (hg.trans hlen.symm)]
  rw [triAll_chunks _ build p.keys.length p.blocks eta gamma (by intros; simp [build]) he hg]
  change triAll (blockPass xs p.keys axis color) p.blocks
    (chunks p.keys.length p.blocks.length eta) (chunks p.keys.length p.blocks.length gamma) = _
  rw [triAll_congr_mem _ (fun b es gs =>
      sourceBlock xs p.keys axis color b (es.map Int.ofNat) (gs.map Int.ofNat)) _ _ _]
  · rw [triAll_map_args,← unpack_chunks,← unpack_chunks,triAll_index]
    · rfl
    · rw [unpack_chunks,List.length_map,chunks_length]
    · rw [unpack_chunks,List.length_map,chunks_length]
  · intro b hb es hes gs hgs
    exact blockPass_eq xs p.keys axis color b es gs
      (chunks_width _ _ _ he _ hes) (chunks_width _ _ _ hg _ hgs)

#print axioms triAll_rev
#print axioms triAll_chunks
#print axioms triAll_index
#print axioms prepared_allPass_eq
end GIR.Complexity.ProducerLocalCheckBridge
