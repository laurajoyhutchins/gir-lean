import OAI.Algorithms.SubexponentialSAT.ProgramEncoding

/-! Numerical allowance for the existing frame writer. Each record is
written once from reversed payload bits, then the record order is restored.
This does not charge production of the payload bits or the traversal itself. -/
namespace GIR.Complexity.ProducerFramingBudget
open OAI.Algorithms.SubexponentialSAT

/-- Exact instruction count of the vendored record writer, excluding the
caller's own preparation of the reversed payload. -/
def recordWriteSteps (bits : List Bool) : Nat := 5*bits.length+7

def recordWrites (records : List (List Bool)) : Nat :=
  (records.map recordWriteSteps).sum

theorem recordWrites_exact (records : List (List Bool)) :
    recordWrites records = 5*(records.map List.length).sum+7*records.length := by
  induction records with
  | nil => rfl
  | cons bits records ih =>
    simp only [recordWrites, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    unfold recordWriteSteps at ih ⊢
    omega

theorem recordWrites_le (records : List (List Bool)) :
    recordWrites records ≤ 4*(ProgramEncoding.encodeRecords records).length := by
  rw [recordWrites_exact, ProgramEncoding.encodeRecords_length]
  omega

/-- The reversed accumulator has the same physical bit length. -/
theorem encoded_reverse_length (records : List (List Bool)) :
    (ProgramEncoding.encodeRecords records.reverse).length =
      (ProgramEncoding.encodeRecords records).length := by
  simp only [ProgramEncoding.encodeRecords_length, List.map_reverse,
    List.sum_reverse, List.length_reverse]

/-- Sum of frame-writer calls and the existing 10-times-length reversal
allowance. Initialization of an empty record-list terminator is separate. -/
theorem writes_and_reverse_le (records : List (List Bool)) :
    recordWrites records + 10*(ProgramEncoding.encodeRecords records.reverse).length ≤
      14*(ProgramEncoding.encodeRecords records).length := by
  rw [encoded_reverse_length]
  have h := recordWrites_le records
  omega

example : recordWrites [] = 0 := rfl
example : recordWrites [[]] = 7 := rfl
example : recordWrites [[true,false],[]] = 24 := rfl

#print axioms recordWrites_exact
#print axioms recordWrites_le
#print axioms encoded_reverse_length
#print axioms writes_and_reverse_le
end GIR.Complexity.ProducerFramingBudget
