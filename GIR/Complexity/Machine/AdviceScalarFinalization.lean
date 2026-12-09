import GIR.Complexity.Machine.ProducerCoefficientCanonical
import GIR.Complexity.Representation.SignedTotals

/-! Finalize two nonnegative advice buckets as a canonical signed
coefficient. Negative advice constants are permitted. Reuse the actual
signed addition command with the second operand physically marked
negative; no saturating unsigned subtraction and no host integer oracle. -/
namespace GIR.Complexity.AdviceScalarFinalization
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic
open ProducerCoefficientMachine (Data Code ready atom signedValue)

def signs : Code := .seq (atom (.set 8 false)) (atom (.set 9 true))
def command : Code := .seq signs ProducerCoefficientCanonical.command

theorem signs_eval (a : Data) :
    ∃ b, Eval signs 2 a b ∧ b.stacks = a.stacks ∧
      b.regs 8 = false ∧ b.regs 9 = true := by
  let c := (StructuredProgram.Atom.set (8 : Fin 14) false :
    StructuredProgram.Atom 14 8).eval a
  let b := (StructuredProgram.Atom.set (9 : Fin 14) true :
    StructuredProgram.Atom 14 8).eval c
  exact ⟨b,(Eval.base (StructuredProgram.Eval.atom _ a)).seq
    (Eval.base (StructuredProgram.Eval.atom _ c)),rfl,rfl,rfl⟩

theorem canonical_fields (z : Int) (m : Nat) (neg : Bool)
    (h : (if neg then -(m : Int) else (m : Int)) = z)
    (hz : m = 0 → neg = false) :
    m = z.natAbs ∧ neg = decide (z < 0) := by
  cases neg with
  | false =>
    have he : (m : Int) = z := h
    subst z
    simp
  | true =>
    have he : -(m : Int) = z := h
    subst z
    have hm : m ≠ 0 := by
      intro hm
      exact Bool.noConfusion (hz hm)
    have hp : (0 : Int) < (m : Int) := by omega
    simp [show -(m : Int) < 0 by omega]

/-- Fixed executable finalization, including sign initialization.
The endpoint contains the exact canonical magnitude and sign of the
signed total, including negative values and canonical positive zero. -/
theorem command_eval (a : Data) (p n : Nat) (ha : ready a)
    (hp : a.stacks 0 = binaryNat p) (hn : a.stacks 1 = binaryNat n) :
    ∃ t b, Eval command t a b ∧
      t ≤ 100*((a.stacks 0).length+(a.stacks 1).length+1)^2+
        134*((a.stacks 0).length+(a.stacks 1).length+1)+61 ∧
      b.stacks = Function.update a.stacks 2 (binaryNat ((p : Int)-n).natAbs) ∧
      b.regs 10 = decide ((p : Int)-n < 0) := by
  obtain ⟨c,hc,hcs,hc8,hc9⟩ := signs_eval a
  have hr : ready c := by intro i hi; rw [hcs]; exact ha i hi
  obtain ⟨u,b,m,hb,hu,hbs,hval,hzero,_,_⟩ :=
    ProducerCoefficientCanonical.command_eval c hr
  rw [hcs] at hu hbs
  have hmword : b.stacks 2 = binaryNat m := by simp [hbs]
  rw [hmword,hc8,hc9,hcs,hp,hn] at hval
  simp only [signedValue,BatchRecordModel.binaryNat_toNat,Bool.false_eq_true,
    ite_false,ite_true] at hval
  have hz : (if b.regs 10 then -(m : Int) else (m : Int)) = (p : Int)-n := by
    rw [hval,Int.sub_eq_add_neg]
  obtain ⟨hm,hs⟩ := canonical_fields _ m (b.regs 10) hz hzero
  refine ⟨2+u,b,hc.seq hb,by omega,?_,hs⟩
  rw [hbs,hm]

#print axioms canonical_fields
#print axioms command_eval
end GIR.Complexity.AdviceScalarFinalization
