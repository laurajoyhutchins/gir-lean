import GIR.Complexity.Machine.ProducerCoefficientAddition
import GIR.Complexity.Machine.InsertionKeyMachine

/-! P08: canonical unsigned coordinate addition on the existing finite
arithmetic ports. This is the per-coordinate operation, not the traversal
of two serialized exponent keys. No sign branch, semantic encoding call,
or free normalization occurs in the command. -/
namespace GIR.Complexity.CoordinateAddition
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open ProducerCoefficientMachine (Data Code ready normalize normalize_eval)
open ProducerCoefficientAddition (addMagnitude addMagnitude_eval)

def command : Code := .seq addMagnitude normalize

def budget (a b : Nat) : Nat :=
  100*(a+b+1)^2 + 17*(a+b+1)+30

/-- The same fixed command works for arbitrary unsigned bit words, and
returns the canonical binary encoding of their sum, retaining both input
words and every originally empty scratch port. -/
theorem command_eval (d : Data) (hr : ready d) :
    ∃ t : Nat, ∃ e : Data, Eval command t d e ∧
      t ≤ budget (d.stacks 0).length (d.stacks 1).length ∧
      e.stacks = Function.update d.stacks 2
        (binaryNat (BinaryArithmetic.toNat (d.stacks 0) +
          BinaryArithmetic.toNat (d.stacks 1))) ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  obtain ⟨t,a,w,ha,ht,hv,hl,hs,h8,h9⟩ := addMagnitude_eval d hr
  have h3 : a.stacks 3 = [] := by simp [hs,hr 3 (by decide)]
  have h4 : a.stacks 4 = [] := by simp [hs,hr 4 (by decide)]
  have hw : a.stacks 2 = w := by simp [hs]
  obtain ⟨u,e,he,hu,hes,he8,he9⟩ := normalize_eval a h3 h4
  refine ⟨t+u,e,ha.seq he,?_,?_,he8.trans h8,he9.trans h9⟩
  · rw [hw] at hu
    unfold budget
    omega
  · rw [hes,hw,hv,hs]
    simp

/-- Canonical coordinate input/output boundary for the exact encoder
used by InsertionKeyMachine.keyPayload. The equality is on the physical
word, rather than just on its numerical interpretation. -/
theorem canonical_eval (x y : Nat) (d : Data) (hr : ready d)
    (hx : d.stacks 0 = binaryNat x) (hy : d.stacks 1 = binaryNat y) :
    ∃ t : Nat, ∃ e : Data, Eval command t d e ∧
      t ≤ budget (binaryNat x).length (binaryNat y).length ∧
      e.stacks = Function.update d.stacks 2 (binaryNat (x+y)) ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  obtain ⟨t,e,he,ht,hs,h8,h9⟩ := command_eval d hr
  rw [hx,hy] at ht hs
  rw [BatchRecordModel.binaryNat_toNat,BatchRecordModel.binaryNat_toNat] at hs
  exact ⟨t,e,he,ht,hs,h8,h9⟩

/-- Uniform quadratic per-coordinate allowance under the input width
envelope. Neither the number of coordinates nor record parsing is
included here. -/
theorem budget_le (a b H : Nat) (ha : a ≤ H) (hb : b ≤ H) :
    budget a b ≤ budget H H := by
  have h : a+b+1 ≤ H+H+1 := by omega
  have hp := Nat.pow_le_pow_left h 2
  unfold budget
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 100 hp) (Nat.mul_le_mul_left 17 h)) 30

#print axioms command_eval
#print axioms canonical_eval
#print axioms budget_le
end GIR.Complexity.CoordinateAddition
