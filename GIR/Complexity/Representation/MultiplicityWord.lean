import OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

/-! Restore the exact unused-variable multiplier by a Boolean-stack shift.
The header convention is the existing unary natural encoding (true cells,
then false). This module only charges header inspections; it does not charge
construction of the header, or claim a compiled machine trace. -/
namespace GIR.Complexity.MultiplicityWord
open OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

structure Receipt where
  word : List Bool
  rest : List Bool
  visits : Nat
  deriving DecidableEq, Repr

/-- One token is consumed per iteration. For a positive canonical word a
false low bit is pushed; the zero word is retained unchanged. -/
def shiftLoop (positive : Bool) : List Bool → List Bool → Option Receipt
  | [], _ => none
  | false :: rest, w => some ⟨w, rest, 1⟩
  | true :: rest, w =>
    (shiftLoop positive rest (if positive then false :: w else w)).map
      (fun r => { r with visits := r.visits + 1 })

/-- The zero test examines at most the first two list constructors and one
bit. A canonical positive word cannot equal the one-bit zero word. -/
def restore (header w : List Bool) : Option Receipt :=
  shiftLoop (!(w == [false])) header w

private theorem zeros_cons (n : Nat) (w : List Bool) :
    List.replicate n false ++ false :: w =
      false :: (List.replicate n false ++ w) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Exact cursor, result, and visit count; the suffix is not discarded. -/
theorem shiftLoop_header (positive : Bool) (u : Nat) (rest w : List Bool) :
    shiftLoop positive (List.replicate u true ++ false :: rest) w =
      some ⟨if positive then List.replicate u false ++ w else w, rest, u+1⟩ := by
  induction u generalizing w with
  | zero => cases positive <;> rfl
  | succ u ih =>
    cases positive <;> simp [List.replicate_succ, shiftLoop, ih, zeros_cons]

/-- No power or general multiplication is evaluated by the shift. -/
theorem zeros_value (u : Nat) (w : List Bool) :
    toNat (List.replicate u false ++ w) = 2^u * toNat w := by
  induction u with
  | zero => simp
  | succ u ih =>
    simp only [List.replicate_succ, List.cons_append, toNat_cons, bitVal_false, Nat.zero_add, ih]
    rw [Nat.pow_succ]
    ac_rfl

/-- The upstream canonical convention: zero or a positive terminal bit. -/
def Canonical (w : List Bool) : Prop :=
  w = [false] ∨ ∃ p : List Bool, w = p ++ [true]

theorem restore_header (u : Nat) (rest w : List Bool) :
    restore (List.replicate u true ++ false :: rest) w =
      some ⟨if w == [false] then w else List.replicate u false ++ w, rest, u+1⟩ := by
  unfold restore
  rw [shiftLoop_header]
  cases h : w == [false] <;> rfl

theorem restore_value (u : Nat) (rest w : List Bool) (r : Receipt)
    (h : restore (List.replicate u true ++ false :: rest) w = some r) :
    toNat r.word = 2^u * toNat w := by
  rw [restore_header] at h
  cases he : w == [false]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst r
    exact zeros_value u w
  · have hw : w = [false] := beq_iff_eq.mp he
    subst w
    simp at h
    subst r
    simp

theorem restore_canonical (u : Nat) (rest w : List Bool) (r : Receipt)
    (hw : Canonical w)
    (h : restore (List.replicate u true ++ false :: rest) w = some r) :
    Canonical r.word := by
  rw [restore_header] at h
  cases he : w == [false]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst r
    rcases hw with hz | ⟨p, hp⟩
    · subst w; simp at he
    · exact Or.inr ⟨List.replicate u false ++ p, by simp [hp, List.append_assoc]⟩
  · simp only [he, ↓reduceIte, Option.some.injEq] at h
    subst r
    exact hw

theorem restore_length_visits (u : Nat) (rest w : List Bool) (r : Receipt)
    (h : restore (List.replicate u true ++ false :: rest) w = some r) :
    r.word.length ≤ u+w.length ∧ r.rest = rest ∧ r.visits = u+1 := by
  rw [restore_header] at h
  cases he : w == [false] <;> simp [he] at h <;> subst r <;> simp

theorem restore_missing_terminator (u : Nat) (w : List Bool) :
    restore (List.replicate u true) w = none := by
  unfold restore
  have h (positive : Bool) (v : List Bool) : shiftLoop positive (List.replicate u true) v = none := by
    induction u generalizing v with
    | zero => rfl
    | succ u ih => simp [List.replicate_succ, shiftLoop, ih]
  exact h _ _

example : restore [true,true,false,true] [true,false,true] =
    some ⟨[false,false,true,false,true], [true], 3⟩ := by decide
example : restore [true,true,false] [false] = some ⟨[false], [], 3⟩ := by decide
example : restore [false] [true] = some ⟨[true], [], 1⟩ := by decide
example : restore [true,true] [true] = none := by decide

#print axioms shiftLoop_header
#print axioms zeros_value
#print axioms restore_header
#print axioms restore_value
#print axioms restore_canonical
#print axioms restore_length_visits
#print axioms restore_missing_terminator
end GIR.Complexity.MultiplicityWord
