import GIR.Algebra.CoefficientAlgebra
import GIR.Algebra.OwnershipQuotient

/-! Guarded integer evaluation for the existing ownership quotient. -/
namespace GIR.Algebra.PackedInteger

def rank (R : Nat) : Nat → Exponent → Nat
  | 0, _ => 0
  | _+1, [] => 0
  | k+1, e::es => e + R * rank R k es

theorem rank_zeroVector (R k w : Nat) :
    rank R k (List.replicate w 0) = 0 := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases w with
    | zero => rfl
    | succ w => rw [List.replicate_succ, rank, ih]; simp

theorem rank_zipAdd (R k : Nat) (e f : Exponent) (h : e.length = f.length) :
    rank R k (List.zipWith (·+·) e f) = rank R k e + rank R k f := by
  induction k generalizing e f with
  | zero => simp [rank]
  | succ k ih =>
    cases e with
    | nil => cases f with
      | nil => rfl
      | cons b fs => simp at h
    | cons d es =>
      cases f with
      | nil => simp at h
      | cons b fs =>
        have hh : es.length = fs.length := by simpa using h
        simp [rank, ih es fs hh, Nat.mul_add] <;> omega

def encode (B : Int) (R k : Nat) (p : Poly) : Int :=
  observe (fun e => B ^ rank R k e) p

theorem encode_insert (B : Int) (R k : Nat) (e : Exponent) (c : Int) (p : Poly) :
    encode B R k (insertTerm e c p) = c * B ^ rank R k e + encode B R k p :=
  observe_insert _ _ _ _

theorem encode_add (B : Int) (R k : Nat) (p q : Poly) :
    encode B R k (add p q) = encode B R k p + encode B R k q :=
  observe_add _ _ _

theorem encode_neg (B : Int) (R k : Nat) (p : Poly) :
    encode B R k (neg p) = -encode B R k p :=
  observe_neg _ _

theorem encode_scalar (B : Int) (R k w : Nat) (c : Int) :
    encode B R k (scalar w c) = c := by
  unfold encode
  rw [observe_scalar, rank_zeroVector]
  simp

private theorem observe_congr_on (p : Poly) (f g : Exponent → Int)
    (h : ∀ t ∈ p, f t.1 = g t.1) : observe f p = observe g p := by
  unfold observe
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rcases t with ⟨e,c⟩
  exact congrArg (fun x => c*x) (h (e,c) ht)

theorem encode_mul (B : Int) (R k w : Nat) (p q : Poly)
    (hp : ∀ t ∈ p, t.1.length = w) (hq : ∀ t ∈ q, t.1.length = w) :
    encode B R k (mul p q) = encode B R k p * encode B R k q := by
  unfold encode
  rw [observe_mul]
  calc
    _ = observe (fun e => B ^ rank R k e *
          observe (fun f => B ^ rank R k f) q) p := by
      apply observe_congr_on
      intro t ht
      calc
        _ = observe (fun f => B ^ rank R k t.1 * B ^ rank R k f) q := by
          apply observe_congr_on
          intro u hu
          rw [rank_zipAdd R k t.1 u.1 ((hp t ht).trans (hq u hu).symm), Int.pow_add]
        _ = _ := observe_weight_mul q _ _
    _ = observe (fun e => observe (fun f => B ^ rank R k f) q *
          B ^ rank R k e) p := by
      apply observe_congr
      intro e
      exact Int.mul_comm _ _
    _ = _ := by rw [observe_weight_mul, Int.mul_comm]

def cells (R axis cap : Nat) : Nat := R^axis * (cap+1)

def reduce (B : Int) (R axis cap : Nat) (z : Int) : Int :=
  z % (B ^ cells R axis cap)

/-- Signed coefficient packing in increasing degree order. -/
def pack (B : Int) : List Int → Int
  | [] => 0
  | d::ds => d + B * pack B ds

/-- Center the residue before dividing, so negative digits decode exactly. -/
def digit (H z : Int) : Int := (z + H) % (2*H) - H

def unpack (H : Int) : Nat → Int → List Int
  | 0, _ => []
  | n+1, z => digit H z :: unpack H n ((z + H) / (2*H))

/-- A bounded signed digit is recovered independently of the higher digits. -/
theorem digit_step (H d z : Int) (_hH : 0 < H) (hd : -H ≤ d ∧ d < H) :
    digit H (d + 2*H*z) = d := by
  unfold digit
  have h : d + 2*H*z + H = (d+H) + z*(2*H) := by
    rw [Int.mul_comm z]; omega
  rw [h, Int.add_mul_emod_self_right]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem carry_step (H d z : Int) (_hH : 0 < H) (hd : -H ≤ d ∧ d < H) :
    (d + 2*H*z + H) / (2*H) = z := by
  have h : d + 2*H*z + H = (d+H) + (2*H)*z := by omega
  rw [h, Int.add_mul_ediv_left _ _ (by omega : 2*H ≠ 0)]
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  omega

theorem unpack_pack (H : Int) (ds : List Int) (hH : 0 < H)
    (hd : ∀ d ∈ ds, -H ≤ d ∧ d < H) :
    unpack H ds.length (pack (2*H) ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h := hd d (by simp)
    have hs : ∀ x ∈ ds, -H ≤ x ∧ x < H := fun x hx => hd x (by simp [hx])
    simp only [List.length_cons, pack, unpack, digit_step H d _ hH h, carry_step H d _ hH h]
    rw [ih hs]

/-- Adding arbitrary discarded high digits cannot change the bounded prefix. -/
theorem unpack_pack_high (H : Int) (ds : List Int) (z : Int) (hH : 0 < H)
    (hd : ∀ d ∈ ds, -H ≤ d ∧ d < H) :
    unpack H ds.length (pack (2*H) ds + (2*H)^ds.length*z) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h := hd d (by simp)
    have hs : ∀ x ∈ ds, -H ≤ x ∧ x < H := fun x hx => hd x (by simp [hx])
    rw [List.length_cons, pack, Int.pow_succ', Int.mul_assoc (2*H) ((2*H)^ds.length) z, Int.add_assoc, ← Int.mul_add]
    simp only [unpack, digit_step H d _ hH h, carry_step H d _ hH h]
    rw [ih hs]

/-- Guarded exponent radix: a pair of saturated digits cannot carry. -/
def guardRadix (c : Nat) : Nat := 2*c+3

def guardCells (c a : Nat) : Nat := cells (guardRadix c) a c

/-- Decode a low-to-high prefix, retaining the full active digit. -/
def unrank (R : Nat) : Nat → Nat → Exponent
  | 0, i => [i]
  | a+1, i => i % R :: unrank R a (i / R)

/-- All earlier digits are strictly less than the chosen radix. -/
def GuardPrefix (R : Nat) : Nat → Exponent → Prop
  | 0, [_] => True
  | a+1, d::ds => d < R ∧ GuardPrefix R a ds
  | _, _ => False

theorem unrank_rank (R a : Nat) (e : Exponent) (hR : 0 < R)
    (he : GuardPrefix R a e) : unrank R a (rank R (a+1) e) = e := by
  induction a generalizing e with
  | zero =>
    cases e with
    | nil => simp [GuardPrefix] at he
    | cons x xs => cases xs with
      | nil => simp [unrank, rank]
      | cons y ys => simp [GuardPrefix] at he
  | succ a ih =>
    cases e with
    | nil => simp [GuardPrefix] at he
    | cons d ds =>
      change d < R ∧ GuardPrefix R a ds at he
      simp only [rank, unrank, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he.1,
        Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt he.1, Nat.zero_add]
      rw [ih ds he.2]

/-- Prefix admission for the existing saturated ownership quotient. -/
def QuotientKey (c : Nat) : Nat → Exponent → Prop
  | 0, [d] => d ≤ c
  | a+1, d::ds => d ≤ c+1 ∧ QuotientKey c a ds
  | _, _ => False

theorem project_key (c a : Nat) (e p : Exponent)
    (hp : OwnershipQuotient.project c a e = some p) : QuotientKey c a p := by
  induction a generalizing e p with
  | zero =>
    cases e with
    | nil => simp [OwnershipQuotient.project] at hp
    | cons d ds =>
      by_cases h : d ≤ c
      · simp [OwnershipQuotient.project, h] at hp
        subst p; exact h
      · simp [OwnershipQuotient.project, h] at hp
  | succ a ih =>
    cases e with
    | nil => simp [OwnershipQuotient.project] at hp
    | cons d ds =>
      cases h : OwnershipQuotient.project c a ds with
      | none => simp [OwnershipQuotient.project, h] at hp
      | some q =>
        simp [OwnershipQuotient.project, h] at hp
        subst p
        exact ⟨Nat.min_le_left _ _, ih ds q h⟩

theorem key_length (c a : Nat) (e : Exponent) (he : QuotientKey c a e) :
    e.length = a+1 := by
  induction a generalizing e with
  | zero => cases e with
    | nil => simp [QuotientKey] at he
    | cons d ds => cases ds with
      | nil => rfl
      | cons x xs => simp [QuotientKey] at he
  | succ a ih => cases e with
    | nil => simp [QuotientKey] at he
    | cons d ds =>
      change d ≤ c+1 ∧ QuotientKey c a ds at he
      simp [ih ds he.2]

theorem pair_guard (c a : Nat) (e f : Exponent)
    (he : QuotientKey c a e) (hf : QuotientKey c a f) :
    GuardPrefix (guardRadix c) a (List.zipWith (·+·) e f) := by
  induction a generalizing e f with
  | zero =>
    cases e with
    | nil => simp [QuotientKey] at he
    | cons x xs => cases xs with
      | cons y ys => simp [QuotientKey] at he
      | nil => cases f with
        | nil => simp [QuotientKey] at hf
        | cons y ys => cases ys with
          | nil => trivial
          | cons z zs => simp [QuotientKey] at hf
  | succ a ih =>
    cases e with
    | nil => simp [QuotientKey] at he
    | cons x xs => cases f with
      | nil => simp [QuotientKey] at hf
      | cons y ys =>
        change x ≤ c+1 ∧ QuotientKey c a xs at he
        change y ≤ c+1 ∧ QuotientKey c a ys at hf
        exact ⟨by change x+y < guardRadix c; unfold guardRadix; omega, ih xs ys he.2 hf.2⟩

/-- Adding packed ranks and decoding gives exactly the original quotient
product key (including saturation and truncation). -/
theorem guarded_pair (c a : Nat) (e f : Exponent)
    (he : QuotientKey c a e) (hf : QuotientKey c a f) :
    OwnershipQuotient.project c a
      (unrank (guardRadix c) a
        (rank (guardRadix c) (a+1) e + rank (guardRadix c) (a+1) f)) =
    OwnershipQuotient.combine c a e f := by
  rw [← rank_zipAdd _ _ e f ((key_length c a e he).trans (key_length c a f hf).symm),
    unrank_rank _ _ _ (by unfold guardRadix; omega) (pair_guard c a e f he hf)]
  rfl

/-- Guard cells are at most a factor 2^a larger than the existing quotient. -/
theorem guardCells_bound (c a : Nat) :
    guardCells c a ≤ 2^a * OwnershipQuotient.cells c a := by
  unfold guardCells cells guardRadix
  rw [OwnershipQuotient.cells_formula]
  have h := Nat.pow_le_pow_left (show 2*c+3 ≤ 2*(c+2) by omega) a
  rw [Nat.mul_pow] at h
  calc
    _ ≤ (2^a*(c+2)^a)*(c+1) := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

/-- The modular cutoff is exactly the active-coordinate cutoff. -/
theorem unrank_project_some_iff (R c a i : Nat) (hR : 0 < R) :
    (OwnershipQuotient.project c a (unrank R a i)).isSome = true ↔ i < cells R a c := by
  induction a generalizing i with
  | zero => simp [unrank, OwnershipQuotient.project, cells]; omega
  | succ a ih =>
    simp only [unrank, OwnershipQuotient.project, Option.isSome_map]
    rw [ih, Nat.div_lt_iff_lt_mul hR]
    unfold cells
    rw [Nat.pow_succ]
    constructor <;> intro h <;> simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- Numeric rank-to-quotient scatter target. -/
def guardTarget (c a i : Nat) : Option Nat :=
  (OwnershipQuotient.project c a (unrank (guardRadix c) a i)).map
    (OwnershipQuotient.index c a)

theorem guardTarget_none_iff (c a i : Nat) :
    guardTarget c a i = none ↔ guardCells c a ≤ i := by
  have h := unrank_project_some_iff (guardRadix c) c a i (by unfold guardRadix; omega)
  unfold guardTarget guardCells
  cases hp : OwnershipQuotient.project c a (unrank (guardRadix c) a i) <;>
    simp [hp] at h ⊢ <;> omega

/-- Sparse reference table on integer ranks, used only for proof. -/
def addDigit (i : Nat) (v : Int) : List Int → List Int
  | [] => []
  | d::ds => match i with
    | 0 => (d+v)::ds
    | j+1 => d::addDigit j v ds

@[simp] theorem addDigit_length (i : Nat) (v : Int) (ds : List Int) :
    (addDigit i v ds).length = ds.length := by
  induction ds generalizing i with
  | nil => cases i <;> rfl
  | cons d ds ih => cases i <;> simp [addDigit, ih]

/-- In-range rank insertion adds a monomial to the packed value. -/
theorem pack_addDigit (B : Int) (i : Nat) (v : Int) (ds : List Int) (hi : i < ds.length) :
    pack B (addDigit i v ds) = pack B ds + v*B^i := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp [addDigit, pack]; omega
    | succ i =>
      have h : i < ds.length := by simpa using hi
      simp only [addDigit, pack, ih i h, Int.mul_add, Int.pow_succ]
      rw [show B*(v*B^i) = v*(B^i*B) by ac_rfl]
      omega

theorem addDigit_outside (i : Nat) (v : Int) (ds : List Int) (hi : ds.length ≤ i) :
    addDigit i v ds = ds := by
  induction ds generalizing i with
  | nil => cases i <;> rfl
  | cons d ds ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      have h : ds.length ≤ i := by simpa using hi
      simp [addDigit, ih i h]

abbrev RankedTerms := List (Nat × Int)

def encodeTerms (B : Int) (ts : RankedTerms) : Int :=
  (ts.map fun (i,v) => v*B^i).sum

def rankTable (ts : RankedTerms) (acc : List Int) : List Int :=
  ts.foldl (fun ds t => addDigit t.1 t.2 ds) acc

@[simp] theorem rankTable_length (ts : RankedTerms) (acc : List Int) :
    (rankTable ts acc).length = acc.length := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    change (rankTable ts (addDigit t.1 t.2 acc)).length = acc.length
    rw [ih, addDigit_length]

/-- Every discarded rank is a multiple of the modulus. This is the
complete signed packing identity for the finite coefficient table. -/
theorem rankTable_packed (B : Int) (ts : RankedTerms) (acc : List Int) :
    ∃ high : Int, pack B acc + encodeTerms B ts =
      pack B (rankTable ts acc) + B^acc.length*high := by
  induction ts generalizing acc with
  | nil => exact ⟨0, by simp [encodeTerms, rankTable]⟩
  | cons t ts ih =>
    rcases t with ⟨i,v⟩
    by_cases hi : i < acc.length
    · obtain ⟨h,hh⟩ := ih (addDigit i v acc)
      refine ⟨h,?_⟩
      rw [pack_addDigit B i v acc hi, addDigit_length] at hh
      change pack B acc + (v*B^i + encodeTerms B ts) =
        pack B (rankTable ts (addDigit i v acc)) + B^acc.length*h
      omega
    · obtain ⟨h,hh⟩ := ih acc
      have hi' : acc.length ≤ i := by omega
      refine ⟨h+v*B^(i-acc.length),?_⟩
      change pack B acc + (v*B^i + encodeTerms B ts) =
        pack B (rankTable ts (addDigit i v acc)) + B^acc.length*(h+v*B^(i-acc.length))
      rw [addDigit_outside i v acc hi', Int.mul_add]
      have he : v*B^i = B^acc.length*(v*B^(i-acc.length)) := by
        have hpow := Int.pow_add B acc.length (i-acc.length)
        rw [show acc.length+(i-acc.length) = i by omega] at hpow
        rw [hpow]
        ac_rfl
      omega

@[simp] theorem pack_zeros (B : Int) (n : Nat) : pack B (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, pack, ih]; simp

def coefficients (n : Nat) (ts : RankedTerms) : List Int :=
  rankTable ts (List.replicate n 0)

@[simp] theorem coefficients_length (n : Nat) (ts : RankedTerms) :
    (coefficients n ts).length = n := by simp [coefficients]

/-- Decode all coefficients with one signed integer representation. -/
theorem unpack_encodeTerms (H : Int) (n : Nat) (ts : RankedTerms) (hH : 0 < H)
    (hd : ∀ d ∈ coefficients n ts, -H ≤ d ∧ d < H) :
    unpack H n (encodeTerms (2*H) ts) = coefficients n ts := by
  obtain ⟨h,hh⟩ := rankTable_packed (2*H) ts (List.replicate n 0)
  simp only [pack_zeros, Int.zero_add, List.length_replicate] at hh
  change encodeTerms (2*H) ts = pack (2*H) (coefficients n ts) + (2*H)^n*h at hh
  rw [hh]
  have hp := unpack_pack_high H (coefficients n ts) h hH hd
  simpa only [coefficients_length] using hp

/-- Reference multiplication in the univariate rank domain. The executable
never materializes this Cartesian product. -/
def rankRow (t : Nat × Int) (ys : RankedTerms) : RankedTerms :=
  ys.map fun u => (t.1+u.1,t.2*u.2)

def rankProduct (xs ys : RankedTerms) : RankedTerms :=
  xs.flatMap (fun t => rankRow t ys)

private theorem encodeTerms_append (B : Int) (xs ys : RankedTerms) :
    encodeTerms B (xs++ys) = encodeTerms B xs + encodeTerms B ys := by
  simp [encodeTerms, List.sum_append]

theorem encodeTerms_row (B : Int) (t : Nat × Int) (ys : RankedTerms) :
    encodeTerms B (rankRow t ys) = (t.2*B^t.1)*encodeTerms B ys := by
  induction ys with
  | nil => simp [encodeTerms, rankRow]
  | cons u ys ih =>
    rcases t with ⟨i,v⟩
    rcases u with ⟨j,w⟩
    change v*w*B^(i+j) + encodeTerms B (rankRow (i,v) ys) =
      v*B^i*(w*B^j + encodeTerms B ys)
    rw [ih, Int.pow_add, Int.mul_add]
    have h : v*w*(B^i*B^j) = v*B^i*(w*B^j) := by ac_rfl
    rw [h]

theorem encodeTerms_product (B : Int) (xs ys : RankedTerms) :
    encodeTerms B (rankProduct xs ys) = encodeTerms B xs * encodeTerms B ys := by
  induction xs with
  | nil => simp [rankProduct, encodeTerms]
  | cons t xs ih =>
    change encodeTerms B (rankRow t ys ++ rankProduct xs ys) =
      (t.2*B^t.1 + encodeTerms B xs)*encodeTerms B ys
    rw [encodeTerms_append, encodeTerms_row, ih, Int.add_mul]

/-- One integer product replaces the entire explicit pair enumeration. -/
def packedProduct (H : Int) (n : Nat) (x y : Int) : List Int :=
  unpack H n (x*y)

theorem packedProduct_eq (H : Int) (n : Nat) (xs ys : RankedTerms) (hH : 0 < H)
    (hd : ∀ d ∈ coefficients n (rankProduct xs ys), -H ≤ d ∧ d < H) :
    packedProduct H n (encodeTerms (2*H) xs) (encodeTerms (2*H) ys) =
      coefficients n (rankProduct xs ys) := by
  unfold packedProduct
  rw [← encodeTerms_product]
  exact unpack_encodeTerms H n _ hH hd

/-- Executable coefficient routing after the guard convolution. The index
of a legal projected key in the packed guard layout is retained. -/
def guardRankTarget (c a i : Nat) : Option Nat :=
  (OwnershipQuotient.project c a (unrank (guardRadix c) a i)).map
    (rank (guardRadix c) (a+1))

/-- Host implementation: allocate once and update a single output digit
per raw digit. No coefficient-pair loop occurs in this operation. -/
def guardStep (c a : Nat) (out : Array Int) (t : Int × Nat) : Array Int :=
  match guardRankTarget c a t.2 with
  | none => out
  | some j => out.modify j (·+t.1)

def guardFoldFrom (c a j : Nat) (ds : List Int) (acc : Array Int) : Array Int :=
  (ds.zipIdx j).foldl (guardStep c a) acc

def guardFold (c a : Nat) (ds : List Int) : Array Int :=
  guardFoldFrom c a 0 ds (Array.replicate (guardCells c a) 0)

/-- Packed representation with saturated earlier coordinates and truncated
active coordinate. The base must dominate the intermediate unsigned mass. -/
def guardedMul (H : Int) (c a : Nat) (x y : Int) : Int :=
  pack (2*H) (guardFold c a (packedProduct H (guardCells c a) x y)).toList

theorem guardedMul_eq_rankProduct (H : Int) (c a : Nat) (xs ys : RankedTerms)
    (hH : 0 < H)
    (hd : ∀ d ∈ coefficients (guardCells c a) (rankProduct xs ys), -H ≤ d ∧ d < H) :
    guardedMul H c a (encodeTerms (2*H) xs) (encodeTerms (2*H) ys) =
      pack (2*H) (guardFold c a (coefficients (guardCells c a) (rankProduct xs ys))).toList := by
  unfold guardedMul
  rw [packedProduct_eq H _ xs ys hH hd]

/-- Unsigned input mass supplies a carry-free base without any
assumption on cancellation or uniqueness of ranks. -/
def mass (ts : RankedTerms) : Nat := (ts.map (fun t => t.2.natAbs)).sum

theorem addDigit_bound (i : Nat) (v : Int) (ds : List Int) (m : Nat)
    (h : ∀ d ∈ ds, d.natAbs ≤ m) :
    ∀ d ∈ addDigit i v ds, d.natAbs ≤ m+v.natAbs := by
  induction ds generalizing i with
  | nil => cases i <;> simp [addDigit]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ d ∈ xs, d.natAbs ≤ m := fun d hd => h d (by simp [hd])
    cases i with
    | zero =>
      intro d hd
      simp only [addDigit, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right hx _)
      · exact Nat.le_trans (ht d hd) (Nat.le_add_right _ _)
    | succ i =>
      intro d hd
      simp only [addDigit, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact Nat.le_trans hx (Nat.le_add_right _ _)
      · exact ih i ht d hd

theorem rankTable_bound (ts : RankedTerms) (acc : List Int) (m : Nat)
    (h : ∀ d ∈ acc, d.natAbs ≤ m) :
    ∀ d ∈ rankTable ts acc, d.natAbs ≤ m+mass ts := by
  induction ts generalizing acc m with
  | nil => simpa [rankTable, mass] using h
  | cons t ts ih =>
    intro d hd
    change d ∈ rankTable ts (addDigit t.1 t.2 acc) at hd
    have hb := ih (addDigit t.1 t.2 acc) (m+t.2.natAbs)
      (addDigit_bound t.1 t.2 acc m h) d hd
    simpa [mass, Nat.add_assoc] using hb

theorem coefficients_bound (n : Nat) (ts : RankedTerms) :
    ∀ d ∈ coefficients n ts, d.natAbs ≤ mass ts := by
  have h : ∀ d ∈ List.replicate n (0:Int), d.natAbs ≤ 0 := by
    intro d hd
    have he := List.eq_of_mem_replicate hd
    subst d; exact Nat.le_refl _
  simpa [coefficients] using rankTable_bound ts (List.replicate n 0) 0 h

private theorem mass_append (xs ys : RankedTerms) : mass (xs++ys) = mass xs+mass ys := by
  simp [mass, List.sum_append]

theorem mass_row (t : Nat × Int) (ys : RankedTerms) :
    mass (rankRow t ys) = t.2.natAbs * mass ys := by
  induction ys with
  | nil => simp [mass, rankRow]
  | cons u ys ih =>
    change (t.2*u.2).natAbs + mass (rankRow t ys) = t.2.natAbs*(u.2.natAbs + mass ys)
    rw [Int.natAbs_mul, ih, Nat.mul_add]

theorem mass_product (xs ys : RankedTerms) : mass (rankProduct xs ys) = mass xs * mass ys := by
  induction xs with
  | nil => simp [mass, rankProduct]
  | cons t xs ih =>
    change mass (rankRow t ys ++ rankProduct xs ys) = (t.2.natAbs + mass xs)*mass ys
    rw [mass_append, mass_row, ih, Nat.add_mul]

theorem signed_bound_of_mass (H : Int) (d : Int) (h : (d.natAbs : Int) < H) :
    -H ≤ d ∧ d < H := by
  have hp : d ≤ (d.natAbs : Int) := Int.le_natAbs
  have hn : -d ≤ (d.natAbs : Int) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -d))
  omega

/-- A sufficient carry-free bound using only the two input masses. -/
theorem guardedMul_correct_mass (H : Int) (c a : Nat) (xs ys : RankedTerms)
    (hH : (mass xs * mass ys : Nat) < H) :
    guardedMul H c a (encodeTerms (2*H) xs) (encodeTerms (2*H) ys) =
      pack (2*H) (guardFold c a (coefficients (guardCells c a) (rankProduct xs ys))).toList := by
  apply guardedMul_eq_rankProduct H c a xs ys (by omega)
  intro d hd
  have hm := coefficients_bound (guardCells c a) (rankProduct xs ys) d hd
  rw [mass_product] at hm
  exact signed_bound_of_mass H d (by omega)

/-- Observation of consecutive coefficient digits, in ascending rank order. -/
def weightedDigits (w : Nat → Int) : Nat → List Int → Int
  | _, [] => 0
  | j, d::ds => d*w j + weightedDigits w (j+1) ds

theorem weightedDigits_addDigit (w : Nat → Int) (j i : Nat) (v : Int) (ds : List Int) :
    weightedDigits w j (addDigit i v ds) = weightedDigits w j ds +
      (if i < ds.length then v*w (j+i) else 0) := by
  induction ds generalizing j i with
  | nil => cases i <;> simp [addDigit, weightedDigits]
  | cons d ds ih =>
    cases i with
    | zero => simp [addDigit, weightedDigits, Int.add_mul]; omega
    | succ i =>
      simp only [addDigit, weightedDigits, ih, List.length_cons, Nat.succ_lt_succ_iff]
      rw [show j+1+i = j+(i+1) by omega]
      omega

def rankedObserve (w : Nat → Int) (n : Nat) (ts : RankedTerms) : Int :=
  (ts.map fun (i,v) => if i<n then v*w i else 0).sum

theorem weightedDigits_rankTable (w : Nat → Int) (ts : RankedTerms) (acc : List Int) :
    weightedDigits w 0 (rankTable ts acc) = weightedDigits w 0 acc +
      rankedObserve w acc.length ts := by
  induction ts generalizing acc with
  | nil => simp [rankTable, rankedObserve]
  | cons t ts ih =>
    change weightedDigits w 0 (rankTable ts (addDigit t.1 t.2 acc)) = _
    rw [ih, weightedDigits_addDigit, addDigit_length]
    rcases t with ⟨i,v⟩
    change weightedDigits w 0 acc + (if i < acc.length then v*w (0+i) else 0) +
      rankedObserve w acc.length ts = weightedDigits w 0 acc +
        ((if i<acc.length then v*w i else 0) + rankedObserve w acc.length ts)
    rw [Nat.zero_add, Int.add_assoc]

theorem weightedDigits_zeros (w : Nat → Int) (j n : Nat) :
    weightedDigits w j (List.replicate n 0) = 0 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, weightedDigits, ih]; simp

theorem weightedDigits_coefficients (w : Nat → Int) (n : Nat) (ts : RankedTerms) :
    weightedDigits w 0 (coefficients n ts) = rankedObserve w n ts := by
  simp [coefficients, weightedDigits_rankTable, weightedDigits_zeros]

def guardRead (xs : Array Int) (k : Nat) : Int := xs[k]?.getD 0

@[simp] theorem guardStep_size (c a : Nat) (xs : Array Int) (t : Int × Nat) :
    (guardStep c a xs t).size = xs.size := by
  unfold guardStep
  split <;> simp

theorem guardStep_read (c a : Nat) (xs : Array Int) (t : Int × Nat) (k : Nat)
    (hk : k < xs.size) : guardRead (guardStep c a xs t) k = guardRead xs k +
      t.1*(if guardRankTarget c a t.2 = some k then 1 else 0) := by
  unfold guardStep guardRead
  cases ht : guardRankTarget c a t.2 with
  | none => simp
  | some j =>
    rw [Array.getElem?_modify, Array.getElem?_eq_getElem hk]
    by_cases h : j=k <;> simp [h]

theorem guardFoldFrom_read (c a j : Nat) (ds : List Int) (acc : Array Int) (k : Nat)
    (hk : k < acc.size) :
    guardRead (guardFoldFrom c a j ds acc) k = guardRead acc k +
      weightedDigits (fun i => if guardRankTarget c a i = some k then 1 else 0) j ds := by
  induction ds generalizing j acc with
  | nil => simp [guardFoldFrom, weightedDigits]
  | cons d ds ih =>
    change guardRead (guardFoldFrom c a (j+1) ds (guardStep c a acc (d,j))) k = _
    rw [ih (j+1) _ (by simpa using hk), guardStep_read _ _ _ _ _ hk]
    simp only [weightedDigits, Int.add_assoc]

theorem guardFold_read (c a : Nat) (ds : List Int) (k : Nat) (hk : k < guardCells c a) :
    guardRead (guardFold c a ds) k =
      weightedDigits (fun i => if guardRankTarget c a i = some k then 1 else 0) 0 ds := by
  unfold guardFold
  rw [guardFoldFrom_read _ _ _ _ _ _ (by simpa using hk)]
  have h : k < (Array.replicate (guardCells c a) (0:Int)).size := by simpa using hk
  simp [guardRead, Array.getElem?_eq_getElem h]

/-- The actual output scatter is exactly the weighted pair sum, for every
output digit. This includes duplicates and signed cancellation. -/
theorem guarded_product_read (H : Int) (c a : Nat) (xs ys : RankedTerms) (k : Nat)
    (hk : k < guardCells c a) (hH : 0 < H)
    (hd : ∀ d ∈ coefficients (guardCells c a) (rankProduct xs ys), -H ≤ d ∧ d < H) :
    guardRead (guardFold c a (packedProduct H (guardCells c a)
      (encodeTerms (2*H) xs) (encodeTerms (2*H) ys))) k =
    rankedObserve (fun i => if guardRankTarget c a i = some k then 1 else 0)
      (guardCells c a) (rankProduct xs ys) := by
  rw [packedProduct_eq H _ _ _ hH hd, guardFold_read _ _ _ _ hk,
    weightedDigits_coefficients]

/-- The array scatter's actual target is the original quotient product key,
represented in the guard layout. -/
theorem guardRankTarget_pair (c a : Nat) (e f : Exponent)
    (he : QuotientKey c a e) (hf : QuotientKey c a f) :
    guardRankTarget c a (rank (guardRadix c) (a+1) e + rank (guardRadix c) (a+1) f) =
      (OwnershipQuotient.combine c a e f).map (rank (guardRadix c) (a+1)) := by
  unfold guardRankTarget
  rw [guarded_pair c a e f he hf]

theorem guardRankTarget_none_iff (c a i : Nat) :
    guardRankTarget c a i = none ↔ guardCells c a ≤ i := by
  have h := guardTarget_none_iff c a i
  unfold guardRankTarget guardTarget at *
  cases hp : OwnershipQuotient.project c a (unrank (guardRadix c) a i) <;>
    simp [hp] at h ⊢ <;> exact h

/-- The raw truncation condition is redundant when observing a legal
output target; rejected ranks never contribute to any output cell. -/
theorem rankedObserve_guard (c a k : Nat) (ts : RankedTerms) :
    rankedObserve (fun i => if guardRankTarget c a i = some k then 1 else 0)
      (guardCells c a) ts =
    (ts.map fun (i,v) => if guardRankTarget c a i = some k then v else 0).sum := by
  unfold rankedObserve
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rcases t with ⟨i,v⟩
  by_cases hi : i < guardCells c a
  · by_cases h : guardRankTarget c a i = some k <;> simp [hi,h]
  · have h := (guardRankTarget_none_iff c a i).2 (by omega)
    simp [hi,h]

def rankKeys (c a : Nat) (p : Poly) : RankedTerms :=
  p.map fun (e,v) => (rank (guardRadix c) (a+1) e,v)

def projectKeys (c a : Nat) (p : Poly) : Poly :=
  p.filterMap fun (e,v) => (OwnershipQuotient.project c a e).map (fun k => (k,v))

/-- Direct quotient product observation, used as a specification only. -/
def quotientProductTerms (c a : Nat) (p q : Poly) : RankedTerms :=
  p.flatMap fun (e,v) => q.filterMap fun (f,w) =>
    (OwnershipQuotient.combine c a e f).map (fun k => (rank (guardRadix c) (a+1) k,v*w))

private theorem row_guard_observe (c a k : Nat) (e : Exponent) (v : Int) (q : Poly)
    (he : QuotientKey c a e) (hq : ∀ t ∈ q, QuotientKey c a t.1) :
    ((rankRow (rank (guardRadix c) (a+1) e,v) (rankKeys c a q)).map fun (i,z) =>
      if guardRankTarget c a i = some k then z else 0).sum =
    ((quotientProductTerms c a [(e,v)] q).map fun (i,z) => if i=k then z else 0).sum := by
  induction q with
  | nil => rfl
  | cons t q ih =>
    rcases t with ⟨f,w⟩
    have hf := hq (f,w) (by simp)
    have ht : ∀ t ∈ q, QuotientKey c a t.1 := fun t ht => hq t (by simp [ht])
    have h := ih ht
    change (if guardRankTarget c a (rank (guardRadix c) (a+1) e +
      rank (guardRadix c) (a+1) f) = some k then v*w else 0) +
      ((rankRow (rank (guardRadix c) (a+1) e,v) (rankKeys c a q)).map fun (i,z) =>
        if guardRankTarget c a i = some k then z else 0).sum = _
    rw [guardRankTarget_pair c a e f he hf, h]
    cases hc : OwnershipQuotient.combine c a e f with
    | none => simp [quotientProductTerms, hc]
    | some p => simp [quotientProductTerms, hc]

/-- Every guarded coefficient equals the direct signed quotient convolution.
Both sides refer to the same original projected exponent keys. -/
theorem quotient_product_observe (c a k : Nat) (p q : Poly)
    (hp : ∀ t ∈ p, QuotientKey c a t.1) (hq : ∀ t ∈ q, QuotientKey c a t.1) :
    ((rankProduct (rankKeys c a p) (rankKeys c a q)).map fun (i,z) =>
      if guardRankTarget c a i = some k then z else 0).sum =
    ((quotientProductTerms c a p q).map fun (i,z) => if i=k then z else 0).sum := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,v⟩
    have he := hp (e,v) (by simp)
    have ht : ∀ t ∈ p, QuotientKey c a t.1 := fun t ht => hp t (by simp [ht])
    have h := row_guard_observe c a k e v q he hq
    change ((rankRow (rank (guardRadix c) (a+1) e,v) (rankKeys c a q) ++
      rankProduct (rankKeys c a p) (rankKeys c a q)).map fun (i,z) =>
      if guardRankTarget c a i = some k then z else 0).sum = _
    rw [List.map_append, List.sum_append, h, ih ht]
    unfold quotientProductTerms
    simp

/-- Kernel-checked exact output coefficient of the guarded integer product,
under the quotient-key invariant and an explicit input-mass bound. -/
theorem guarded_quotient_product (H : Int) (c a : Nat) (p q : Poly) (k : Nat)
    (hk : k < guardCells c a) (hp : ∀ t ∈ p, QuotientKey c a t.1)
    (hq : ∀ t ∈ q, QuotientKey c a t.1)
    (hH : (mass (rankKeys c a p) * mass (rankKeys c a q) : Nat) < H) :
    guardRead (guardFold c a (packedProduct H (guardCells c a)
      (encodeTerms (2*H) (rankKeys c a p)) (encodeTerms (2*H) (rankKeys c a q)))) k =
    ((quotientProductTerms c a p q).map fun (i,z) => if i=k then z else 0).sum := by
  rw [guarded_product_read H c a _ _ k hk (by omega), rankedObserve_guard,
    quotient_product_observe c a k p q hp hq]
  intro d hd
  have hm := coefficients_bound (guardCells c a) (rankProduct (rankKeys c a p) (rankKeys c a q)) d hd
  rw [mass_product] at hm
  exact signed_bound_of_mass H d (by omega)

theorem guardFoldFrom_size (c a j : Nat) (ds : List Int) (acc : Array Int) :
    (guardFoldFrom c a j ds acc).size = acc.size := by
  induction ds generalizing j acc with
  | nil => rfl
  | cons d ds ih =>
    change (guardFoldFrom c a (j+1) ds (guardStep c a acc (d,j))).size = acc.size
    rw [ih, guardStep_size]

@[simp] theorem guardFold_size (c a : Nat) (ds : List Int) :
    (guardFold c a ds).size = guardCells c a := by simp [guardFold, guardFoldFrom_size]

theorem selected_mass_bound (P : Nat → Prop) [DecidablePred P] (ts : RankedTerms) :
    Int.natAbs ((ts.map fun (i,v) => if P i then v else (0:Int)).sum) ≤ mass ts := by
  induction ts with
  | nil => simp [mass]
  | cons t ts ih =>
    rcases t with ⟨i,v⟩
    change ((if P i then v else 0) + (ts.map fun (i,v) => if P i then v else 0).sum).natAbs ≤
      v.natAbs+mass ts
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    by_cases h : P i
    · rw [ite_eq_left h]
      exact Nat.add_le_add_left ih _
    · rw [ite_eq_right h, Int.natAbs_zero, Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- Repacking the reduced output retains all signed digits with the same
input-mass bound. Thus packed products may be composed without a new base. -/
theorem guardedMul_unpack (H : Int) (c a : Nat) (xs ys : RankedTerms)
    (hH : (mass xs * mass ys : Nat) < H) :
    unpack H (guardCells c a) (guardedMul H c a (encodeTerms (2*H) xs) (encodeTerms (2*H) ys)) =
      (guardFold c a (coefficients (guardCells c a) (rankProduct xs ys))).toList := by
  rw [guardedMul_correct_mass H c a xs ys hH]
  let out := guardFold c a (coefficients (guardCells c a) (rankProduct xs ys))
  have hlen : out.toList.length = guardCells c a := by simp [out]
  change unpack H (guardCells c a) (pack (2*H) out.toList) = out.toList
  rw [← hlen]
  apply unpack_pack H out.toList (by omega)
  intro d hd
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hd
  have hk' : k < guardCells c a := by omega
  have ho : guardRead out k = d := by
    rw [Array.getElem_toList] at he
    unfold guardRead
    rw [Array.getElem?_eq_getElem (by simpa only [Array.length_toList] using hk), he]
    rfl
  have hv : guardRead out k = ((rankProduct xs ys).map fun (i,v) =>
      if guardRankTarget c a i = some k then v else 0).sum := by
    dsimp [out]
    rw [guardFold_read _ _ _ _ hk', weightedDigits_coefficients, rankedObserve_guard]
  have hm := selected_mass_bound (fun i => guardRankTarget c a i = some k) (rankProduct xs ys)
  rw [← hv, ho, mass_product] at hm
  exact signed_bound_of_mass H d (by omega)

#print axioms guardedMul_unpack
#print axioms guarded_quotient_product
#print axioms guarded_product_read
#print axioms guardedMul_correct_mass
#print axioms packedProduct_eq
#print axioms guardedMul_eq_rankProduct
#print axioms encode_mul
#print axioms unpack_pack_high
#print axioms guarded_pair
#print axioms guardCells_bound

end GIR.Algebra.PackedInteger
