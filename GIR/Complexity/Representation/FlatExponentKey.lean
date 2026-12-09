import GIR.Complexity.Representation.StorageAccounting
import OAI.Algorithms.SubexponentialSAT.ExecCNFMembership
import OAI.Algorithms.SubexponentialSAT.ProgramEncoding

/-! Reuse the recovered self-delimiting record format and its actual
primitive membership machine. No new word equality controller is needed. -/
namespace GIR.Complexity
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open BitProgram

/-- Exact Boolean encoding, rather than the abstract separator-cell
account from StorageAccounting. All coordinates retain their width. -/
def flatExponentKey (b : Nat) (e : Exponent) : List Bool :=
  ProgramEncoding.encodeRecords (encodeKey b e)

theorem flatExponentKey_eq_iff (b : Nat) (e f : Exponent)
    (he : ∀ v ∈ e, v < 2^b) (hf : ∀ v ∈ f, v < 2^b) :
    flatExponentKey b e = flatExponentKey b f ↔ e = f := by
  constructor
  · intro h
    have hr := congrArg ProgramEncoding.readRecords h
    simp only [flatExponentKey,ProgramEncoding.readRecords_encodeRecords,
      Option.some.injEq,Prod.mk.injEq,true_and,and_true] at hr
    exact (encodeKey_injective_on b e f he hf).mp hr
  · intro h
    rw [h]

theorem flatExponentKey_length (b : Nat) (e : Exponent) :
    (flatExponentKey b e).length ≤ 1+(2*b+2)*e.length := by
  unfold flatExponentKey
  have h := ProgramEncoding.encodeRecords_length_le (encodeKey b e) b (by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact (encodeCoord_length b v).le)
  simpa [encodeKey] using h

/-- Test equality using the already implemented raw record membership
program on a singleton list. Its real input includes both complete
framed keys. This is an actual primitive execution theorem, conditional
only on the coordinate-width bounds required for injectivity. -/
theorem flatExponentKey_primitive_eq (b : Nat) (e f : Exponent)
    (he : ∀ v ∈ e, v < 2^b) (hf : ∀ v ∈ f, v < 2^b) :
    (primitive ExecCNFMembership.rawMembershipProgram).OutputsInTime
      (ExecCNFMembership.rawInput (flatExponentKey b e) [flatExponentKey b f])
      (decide (e = f))
      (primitiveOverhead ExecCNFMembership.rawMembershipProgram *
        (100 * ((ExecCNFMembership.rawInput (flatExponentKey b e)
          [flatExponentKey b f]).length + 1)^2 + 1)) := by
  have h := ExecCNFMembership.rawMembership_primitive_outputs
    (flatExponentKey b e) [flatExponentKey b f]
  simpa only [List.mem_singleton,flatExponentKey_eq_iff b e f he hf] using h

#print axioms flatExponentKey_eq_iff
#print axioms flatExponentKey_length
#print axioms flatExponentKey_primitive_eq
end GIR.Complexity
