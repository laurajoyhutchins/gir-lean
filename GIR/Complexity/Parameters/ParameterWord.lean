import OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

/-! Explicit bit-list schedule prefix. Charges count source inspections and
upstream arithmetic events, not compiled machine transitions. -/
namespace GIR.Complexity
open OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

abbrev incrementWord (w : List Bool) := addRun true [] w

theorem incrementWord_spec (w : List Bool) :
    toNat (incrementWord w).1 = toNat w+1 ∧
    (incrementWord w).1.length ≤ w.length+1 ∧
    (incrementWord w).2.length ≤ 12*(w.length+1) := by
  have h := addRun_correct_and_cost true [] w
  refine ⟨by simpa using h.1, ?_, by simpa using h.2⟩
  unfold incrementWord
  rw [addRun_eq]
  simpa using length_addCarry true [] w

structure LogWordReceipt where
  nonzero : Bool
  word : List Bool
  charge : Nat
  deriving Repr

/-- Scan from the high end of a little-endian word. A true highest bit
starts the logarithm at zero; every lower bit increments that index.
Redundant high zeros are allowed, as is the all-zero word. -/
def logWord : List Bool → LogWordReceipt
  | [] => ⟨false,[],1⟩
  | a::as =>
    let r := logWord as
    if r.nonzero then
      let w := incrementWord r.word
      ⟨true,w.1,r.charge+w.2.length+1⟩
    else ⟨a,[],r.charge+1⟩

theorem logWord_value (xs : List Bool) :
    ((logWord xs).nonzero = true ↔ 0 < toNat xs) ∧
    toNat (logWord xs).word = (toNat xs).log2 := by
  induction xs with
  | nil => simp [logWord]
  | cons a as ih =>
    cases h : (logWord as).nonzero with
    | false =>
      have hz : toNat as = 0 := by simp [h] at ih; omega
      cases a <;> simp [logWord,h,hz,Nat.log2_def]
    | true =>
      have hp := ih.1.mp h
      have hi := (incrementWord_spec (logWord as).word).1
      have hl : (bitVal a+2*toNat as).log2 = (toNat as).log2+1 := by
        rw [Nat.log2_def (bitVal a+2*toNat as)]
        have h2 : 2 ≤ bitVal a+2*toNat as := by omega
        have hd : (bitVal a+2*toNat as)/2 = toNat as := by cases a <;> simp <;> omega
        simp only [h2,ite_true,hd]
      simp only [logWord,h,ite_true,toNat_cons]
      constructor
      · simp; omega
      · rw [hi,ih.2,hl]

theorem logWord_length (xs : List Bool) : (logWord xs).word.length ≤ xs.length := by
  induction xs with
  | nil => simp [logWord]
  | cons a as ih =>
    have hi := (incrementWord_spec (logWord as).word).2.1
    simp only [logWord,List.length_cons]
    split <;> simp only [List.length_nil] <;> omega

theorem logWord_charge (xs : List Bool) : (logWord xs).charge ≤ 13*(xs.length+1)*(xs.length+1) := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    have hi := (incrementWord_spec (logWord as).word).2.2
    have hl := logWord_length as
    simp only [logWord,List.length_cons]
    have hm : 13*(as.length+1)*(as.length+1)+12*(as.length+1)+1 ≤
      13*(as.length+1+1)*(as.length+1+1) := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
      omega
    split <;> simp only <;> omega

/-- Detect nonzero by inspecting Boolean cells only. -/
theorem anyBit_false_iff (xs : List Bool) : xs.any id = false ↔ toNat xs = 0 := by
  induction xs with
  | nil => simp
  | cons a as ih => cases a <;> simp [ih] <;> omega

def belowThree : List Bool → Bool
  | [] | [_] => true
  | a::b::as => !(a && b) && !(as.any id)

theorem belowThree_spec (xs : List Bool) : belowThree xs = true ↔ toNat xs < 3 := by
  cases xs with
  | nil => decide
  | cons a as =>
    cases as with
    | nil => cases a <;> decide
    | cons b bs =>
      have h := anyBit_false_iff bs
      cases a <;> cases b <;> simp [belowThree,h] <;> omega

def clampScale (w : List Bool) : List Bool := if belowThree w then [true,true] else w

theorem clampScale_value (w : List Bool) : toNat (clampScale w) = max 3 (toNat w) := by
  have h := belowThree_spec w
  unfold clampScale
  split
  · rename_i ht
    have hl := h.mp ht
    rw [Nat.max_eq_left (by omega : toNat w ≤ 3)]
    decide
  · rename_i ht
    have hl : 3 ≤ toNat w := by
      apply Nat.le_of_not_gt
      intro hlt
      exact ht (h.mpr (by omega))
    rw [Nat.max_eq_right hl]

theorem clampScale_length (w : List Bool) : (clampScale w).length ≤ w.length+2 := by
  unfold clampScale
  split <;> simp <;> omega

/-- Compute the denominator from a binary word for the original ambient n.
No natural-number log, power or comparison oracle is used by this prefix. -/
def scheduleWord (w : List Bool) : List Bool :=
  let n2 := (incrementWord (incrementWord w).1).1
  let l1 := logWord n2
  let l2 := logWord l1.word
  clampScale l2.word

def scheduleWordCharge (w : List Bool) : Nat :=
  let i1 := incrementWord w
  let i2 := incrementWord i1.1
  let l1 := logWord i2.1
  let l2 := logWord l1.word
  i1.2.length+i2.2.length+l1.charge+l2.charge+l2.word.length+4

theorem scheduleWord_value (w : List Bool) :
    toNat (scheduleWord w) = max 3 ((toNat w+2).log2.log2) := by
  unfold scheduleWord
  rw [clampScale_value,(logWord_value _).2,(logWord_value _).2,
    (incrementWord_spec _).1,(incrementWord_spec _).1]

theorem scheduleWord_positive (w : List Bool) : 0 < toNat (scheduleWord w) := by
  rw [scheduleWord_value]; omega

theorem scheduleWord_length (w : List Bool) : (scheduleWord w).length ≤ w.length+4 := by
  dsimp only [scheduleWord]
  have h1 := (incrementWord_spec w).2.1
  have h2 := (incrementWord_spec (incrementWord w).1).2.1
  have h3 := logWord_length (incrementWord (incrementWord w).1).1
  have h4 := logWord_length (logWord (incrementWord (incrementWord w).1).1).word
  have h5 := clampScale_length (logWord (logWord (incrementWord (incrementWord w).1).1).word).word
  omega

theorem scheduleWord_charge (w : List Bool) : scheduleWordCharge w ≤ 60*(w.length+3)*(w.length+3) := by
  let i1 := incrementWord w
  let i2 := incrementWord i1.1
  let l1 := logWord i2.1
  let l2 := logWord l1.word
  have h1 := (incrementWord_spec w).2
  have h2 := (incrementWord_spec i1.1).2
  have h3 := logWord_length i2.1
  have h4 := logWord_length l1.word
  have h5 := logWord_charge i2.1
  have h6 := logWord_charge l1.word
  change i1.1.length ≤ w.length+1 ∧ i1.2.length ≤ 12*(w.length+1) at h1
  change i2.1.length ≤ i1.1.length+1 ∧ i2.2.length ≤ 12*(i1.1.length+1) at h2
  change l1.word.length ≤ i2.1.length at h3
  change l2.word.length ≤ l1.word.length at h4
  change l1.charge ≤ 13*(i2.1.length+1)*(i2.1.length+1) at h5
  change l2.charge ≤ 13*(l1.word.length+1)*(l1.word.length+1) at h6
  have hi : i2.1.length+1 ≤ w.length+3 := by omega
  have hl : l1.word.length+1 ≤ w.length+3 := by omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 13 hi) hi
  have hn := Nat.mul_le_mul (Nat.mul_le_mul_left 13 hl) hl
  have hP : w.length+3 ≤ (w.length+3)*(w.length+3) := by
    simpa using Nat.mul_le_mul_right (w.length+3) (show 1 ≤ w.length+3 by omega)
  simp only [Nat.mul_assoc] at h5 h6 hm hn
  change i1.2.length+i2.2.length+l1.charge+l2.charge+l2.word.length+4 ≤ _
  rw [Nat.mul_assoc]
  omega

example : scheduleWord [] = [true,true] := by decide
example : toNat (scheduleWord [false,false,false]) = 3 := by decide
example : toNat (scheduleWord (List.replicate 16 false ++ [true])) = 4 := by decide
example : toNat (scheduleWord (List.replicate 32 true)) = 5 := by decide

#print axioms incrementWord_spec
#print axioms logWord_value
#print axioms logWord_length
#print axioms logWord_charge
#print axioms anyBit_false_iff
#print axioms belowThree_spec
#print axioms clampScale_value
#print axioms clampScale_length
#print axioms scheduleWord_value
#print axioms scheduleWord_positive
#print axioms scheduleWord_length
#print axioms scheduleWord_charge
end GIR.Complexity
