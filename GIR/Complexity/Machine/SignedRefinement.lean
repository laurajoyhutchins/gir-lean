import GIR.Complexity.Representation.SignedArithmetic

namespace GIR.Complexity
open OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

/-- Zero-extend both little-endian inputs in one pass. -/
def pairBits : List Bool → List Bool → List (Bool × Bool)
  | [], ys => ys.map (fun b => (false,b))
  | a::xs, [] => (a,false)::pairBits xs []
  | a::xs, b::ys => (a,b)::pairBits xs ys

theorem pairBits_spec (xs ys : List Bool) :
    (pairBits xs ys).length = max xs.length ys.length ∧
    toNat ((pairBits xs ys).map Prod.fst) = toNat xs ∧
    toNat ((pairBits xs ys).map Prod.snd) = toNat ys := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [pairBits]
    | cons b ys ih =>
      simp [pairBits, List.map_map, Function.comp_def] at ih ⊢
      omega
  | cons a xs ih =>
    cases ys with
    | nil =>
      have h := ih []
      simp [pairBits, h.1, h.2.1, h.2.2]
    | cons b ys =>
      have h := ih ys
      simp [pairBits, h.1, h.2.1, h.2.2, Nat.succ_max_succ]

/-- Trim high zero bits without arithmetic on the encoded value. -/
def trimBits : List Bool → List Bool
  | [] => []
  | b::bs =>
    match trimBits bs with
    | [] => if b then [true] else []
    | c::cs => b::c::cs

theorem trimBits_spec (xs : List Bool) :
    toNat (trimBits xs) = toNat xs ∧ (trimBits xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [trimBits]
  | cons b bs ih =>
    cases h : trimBits bs with
    | nil =>
      rw [h] at ih
      cases b <;> simp [trimBits,h] at * <;> omega
    | cons c cs =>
      rw [h] at ih
      simp [trimBits,h] at * <;> omega

theorem trimBits_idempotent (xs : List Bool) : trimBits (trimBits xs) = trimBits xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases h : trimBits bs with
    | nil => cases b <;> simp [trimBits,h]
    | cons c cs =>
      have hi : trimBits (c::cs) = c::cs := by simpa only [h] using ih
      rw [show trimBits (b::bs) = b::c::cs by simp [trimBits,h]]
      change (match trimBits (c::cs) with | [] => if b then [true] else [] | d::ds => b::d::ds) = b::c::cs
      rw [hi]

theorem trimBits_empty_iff (xs : List Bool) : trimBits xs = [] ↔ toNat xs = 0 := by
  induction xs with
  | nil => simp [trimBits]
  | cons b bs ih =>
    cases h : trimBits bs with
    | nil =>
      have hz := ih.mp h
      cases b <;> simp [trimBits,h,hz]
    | cons c cs =>
      have hn : toNat bs ≠ 0 := by intro hz; have he := ih.mpr hz; rw [h] at he; contradiction
      cases b <;> simp [trimBits,h] <;> omega

/-- Canonical zero has no sign and an empty magnitude. -/
def normalizeSigned (x : SignedWord) : SignedWord :=
  let w := trimBits x.magnitude
  ⟨if w.isEmpty then false else x.negative,w⟩

theorem normalizeSigned_value (x : SignedWord) : (normalizeSigned x).value = x.value := by
  rcases x with ⟨neg,w⟩
  have hv := (trimBits_spec w).1
  cases h : trimBits w with
  | nil =>
    have hz := (trimBits_empty_iff w).mp h
    cases neg <;> simp [normalizeSigned,SignedWord.value,h,hz]
  | cons b bs =>
    cases neg <;> simp [normalizeSigned,SignedWord.value,h] at * <;> omega

theorem normalizeSigned_idempotent (x : SignedWord) :
    normalizeSigned (normalizeSigned x) = normalizeSigned x := by
  rcases x with ⟨neg,w⟩
  have hi := trimBits_idempotent w
  cases h : trimBits w <;> simp [normalizeSigned,h] at * <;> simp [hi]

theorem normalizeSigned_length (x : SignedWord) :
    (normalizeSigned x).magnitude.length ≤ x.magnitude.length := (trimBits_spec _).2

/-- The sign of the final borrow compares arbitrary-width magnitudes. -/
def magnitudeLT (xs ys : List Bool) : Bool := (subtractPairs false (pairBits xs ys)).borrow

theorem magnitudeLT_correct (xs ys : List Bool) :
    magnitudeLT xs ys = true ↔ toNat xs < toNat ys := by
  rw [magnitudeLT,subtractPairs_borrow_iff,(pairBits_spec xs ys).2.1,(pairBits_spec xs ys).2.2]

/-- Subtract the smaller magnitude from the larger. The chosen operand
order, rather than a truncated Nat subtraction, determines the sign. -/
def differenceRun (xs ys : List Bool) : Bool × List Bool :=
  let p := pairBits xs ys
  let r := subtractPairs false p
  if r.borrow then (true,(subtractPairs false (pairBits ys xs)).word) else (false,r.word)

theorem differenceRun_correct (xs ys : List Bool) :
    (SignedWord.mk (differenceRun xs ys).1 (differenceRun xs ys).2).value =
      (toNat xs : Int) - (toNat ys : Int) := by
  have hp := pairBits_spec xs ys
  have hq := pairBits_spec ys xs
  have hb := magnitudeLT_correct xs ys
  unfold magnitudeLT at hb
  cases he : (subtractPairs false (pairBits xs ys)).borrow with
  | false =>
    have hle : toNat ys ≤ toNat xs := by simp [he] at hb; omega
    have h := subtractPairs_noBorrow (pairBits xs ys) (by rw [hp.2.1,hp.2.2]; exact hle)
    rw [hp.2.1,hp.2.2] at h
    simp [differenceRun,he,SignedWord.value,h]
    omega
  | true =>
    have hlt : toNat xs < toNat ys := hb.mp he
    have h := subtractPairs_noBorrow (pairBits ys xs) (by rw [hq.2.1,hq.2.2]; omega)
    rw [hq.2.1,hq.2.2] at h
    simp [differenceRun,he,SignedWord.value,h]
    omega

theorem differenceRun_length (xs ys : List Bool) :
    (differenceRun xs ys).2.length = max xs.length ys.length := by
  simp only [differenceRun]
  split
  · rw [(subtractPairs_lengths _ _).1,(pairBits_spec ys xs).1,Nat.max_comm]
  · rw [(subtractPairs_lengths _ _).1,(pairBits_spec xs ys).1]

/-- Reuse the actual upstream addition receipt for equal signs. For
opposite signs, run the existing borrow loop in the required direction. -/
def signedAddRaw (x y : SignedWord) : SignedWord :=
  if x.negative == y.negative then ⟨x.negative,(addRun false x.magnitude y.magnitude).1⟩
  else
    let r := differenceRun x.magnitude y.magnitude
    ⟨x.negative.xor r.1,r.2⟩

theorem signedAddRaw_value (x y : SignedWord) : (signedAddRaw x y).value = x.value+y.value := by
  rcases x with ⟨sx,xs⟩
  rcases y with ⟨sy,ys⟩
  have ha := (addRun_correct_and_cost false xs ys).1
  have hd := differenceRun_correct xs ys
  cases hr : (differenceRun xs ys).1 <;> cases sx <;> cases sy <;>
    simp [signedAddRaw,SignedWord.value,hr,ha] at * <;> omega

def signedAddNormalized (x y : SignedWord) : SignedWord := normalizeSigned (signedAddRaw x y)

theorem signedAddNormalized_value (x y : SignedWord) :
    (signedAddNormalized x y).value = x.value+y.value := by
  rw [signedAddNormalized,normalizeSigned_value,signedAddRaw_value]

theorem signedAddNormalized_canonical (x y : SignedWord) :
    normalizeSigned (signedAddNormalized x y) = signedAddNormalized x y := normalizeSigned_idempotent _

theorem signedAddNormalized_length (x y : SignedWord) :
    (signedAddNormalized x y).magnitude.length ≤ max x.magnitude.length y.magnitude.length+1 := by
  apply Nat.le_trans (normalizeSigned_length _)
  unfold signedAddRaw
  split
  · rw [addRun_eq]; exact length_addCarry _ _ _
  · rw [differenceRun_length]; omega

/-- Signed subtraction requires only the opposite sign and the same
qualified addition path; normalization removes a negative zero. -/
def signedSubNormalized (x y : SignedWord) : SignedWord :=
  signedAddNormalized x ⟨!y.negative,y.magnitude⟩

theorem signedSubNormalized_value (x y : SignedWord) :
    (signedSubNormalized x y).value = x.value-y.value := by
  rw [signedSubNormalized,signedAddNormalized_value]
  rcases y with ⟨sy,ys⟩
  cases sy <;> simp [SignedWord.value] <;> omega

/-- Count the pairing cells and borrow-loop digits of the selected path.
The second pass is charged precisely when the first pass borrows. -/
def differenceCharge (xs ys : List Bool) : Nat :=
  let p := pairBits xs ys
  let r := subtractPairs false p
  p.length+r.digits+(if r.borrow then
    let q := pairBits ys xs
    q.length+(subtractPairs false q).digits else 0)

theorem differenceCharge_le (xs ys : List Bool) :
    differenceCharge xs ys ≤ 4*max xs.length ys.length := by
  simp only [differenceCharge]
  split <;> simp only [(pairBits_spec xs ys).1,(pairBits_spec ys xs).1,
    (subtractPairs_lengths _ _).2,Nat.max_comm ys.length xs.length] <;> omega

/-- Number of cells inspected by the recursive trimming traversal. -/
def trimVisit : List Bool → Nat
  | [] => 0
  | _::bs => trimVisit bs+1

theorem trimVisit_eq (xs : List Bool) : trimVisit xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [trimVisit,ih]

/-- Source charges: upstream add events, or pairing/borrow digit visits,
plus the trimming scan. Units are not compiled machine transitions. -/
def signedAddCharge (x y : SignedWord) : Nat :=
  (if x.negative == y.negative then (addRun false x.magnitude y.magnitude).2.length
    else differenceCharge x.magnitude y.magnitude) +
  trimVisit (signedAddRaw x y).magnitude

theorem signedAddCharge_le (x y : SignedWord) :
    signedAddCharge x y ≤ 13*(max x.magnitude.length y.magnitude.length+1) := by
  simp only [signedAddCharge,signedAddRaw,trimVisit_eq]
  split
  · simp only
    have h := (addRun_correct_and_cost false x.magnitude y.magnitude).2
    have hl : (addRun false x.magnitude y.magnitude).1.length ≤ max x.magnitude.length y.magnitude.length+1 := by
      rw [addRun_eq]; exact length_addCarry _ _ _
    omega
  · simp only
    have h := differenceCharge_le x.magnitude y.magnitude
    have hl := differenceRun_length x.magnitude y.magnitude
    omega

/-- A normalized magnitude of positive width has its highest bit set. -/
theorem trimmed_lower (xs : List Bool) :
    trimBits xs ≠ [] → 2^((trimBits xs).length-1) ≤ toNat xs := by
  induction xs with
  | nil => simp [trimBits]
  | cons b bs ih =>
    cases h : trimBits bs with
    | nil =>
      cases b <;> simp [trimBits,h] <;> omega
    | cons c cs =>
      have hi := ih (by simp [h])
      simp only [h,List.length_cons,Nat.add_sub_cancel] at hi
      simp only [trimBits,h,List.length_cons,Nat.add_sub_cancel,toNat_cons]
      rw [Nat.pow_succ]
      omega

/-- Canonical magnitudes fit any positive binary-width envelope on the
value. This removes the dependence on redundant high zero digits. -/
theorem trimmed_width_of_bound (xs : List Bool) (B : Nat)
    (h : toNat xs < 2^B) : (trimBits xs).length ≤ B := by
  apply Nat.le_of_not_gt
  intro hbad
  have hn : trimBits xs ≠ [] := by intro he; rw [he] at hbad; simp at hbad
  have hl := trimmed_lower xs hn
  have hp : 2^B ≤ 2^((trimBits xs).length-1) :=
    Nat.pow_le_pow_of_le (by decide) (by omega)
  omega

/-- For normalized words the sign is negative exactly for negative values. -/
theorem normalizeSigned_negative_iff (x : SignedWord) :
    (normalizeSigned x).negative = true ↔ x.value < 0 := by
  rcases x with ⟨neg,w⟩
  cases h : trimBits w with
  | nil =>
    have hz := (trimBits_empty_iff w).mp h
    cases neg <;> simp [normalizeSigned,SignedWord.value,h,hz]
  | cons b bs =>
    have hn : toNat w ≠ 0 := by
      intro hz
      have he := (trimBits_empty_iff w).mpr hz
      rw [h] at he
      contradiction
    cases neg <;> simp [normalizeSigned,SignedWord.value,h] <;> omega

/-- Connect accumulator magnitude bounds directly to canonical width. -/
theorem normalizeSigned_width_of_bound (x : SignedWord) (B : Nat)
    (h : x.value.natAbs < 2^B) : (normalizeSigned x).magnitude.length ≤ B := by
  rcases x with ⟨neg,w⟩
  change (trimBits w).length ≤ B
  apply trimmed_width_of_bound
  cases neg <;> simpa [SignedWord.value] using h

def signedLT (x y : SignedWord) : Bool := (signedSubNormalized x y).negative

theorem signedLT_correct (x y : SignedWord) : signedLT x y = true ↔ x.value < y.value := by
  unfold signedLT signedSubNormalized signedAddNormalized
  rw [normalizeSigned_negative_iff,signedAddRaw_value]
  rcases y with ⟨sy,ys⟩
  cases sy <;> simp [SignedWord.value] <;> omega

example : signedAddNormalized ⟨false,[true]⟩ ⟨true,[true,false,false]⟩ = ⟨false,[]⟩ := by decide
example : signedAddNormalized ⟨true,[true]⟩ ⟨false,[false,true]⟩ = ⟨false,[true]⟩ := by decide
example : signedAddNormalized ⟨false,[true,true]⟩ ⟨false,[true]⟩ = ⟨false,[false,false,true]⟩ := by decide
example : signedSubNormalized ⟨true,[true]⟩ ⟨false,[false,true]⟩ = ⟨true,[true,true]⟩ := by decide
example : signedLT ⟨true,[false,false]⟩ ⟨false,[]⟩ = false := by decide
example : signedLT ⟨true,[false,true]⟩ ⟨true,[true]⟩ = true := by decide

#print axioms pairBits_spec
#print axioms trimBits_spec
#print axioms trimBits_idempotent
#print axioms trimBits_empty_iff
#print axioms normalizeSigned_value
#print axioms normalizeSigned_idempotent
#print axioms normalizeSigned_length
#print axioms magnitudeLT_correct
#print axioms differenceRun_correct
#print axioms differenceRun_length
#print axioms signedAddRaw_value
#print axioms signedAddNormalized_value
#print axioms signedAddNormalized_canonical
#print axioms signedAddNormalized_length
#print axioms signedSubNormalized_value
#print axioms differenceCharge_le
#print axioms trimVisit_eq
#print axioms signedAddCharge_le
#print axioms trimmed_lower
#print axioms trimmed_width_of_bound
#print axioms normalizeSigned_negative_iff
#print axioms normalizeSigned_width_of_bound
#print axioms signedLT_correct
end GIR.Complexity
