import GIR.Complexity.Representation.MultiplicityWord
import GIR.Results.ScheduledOccurrence
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.EncodingBounds
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.CountModel

/-! Connect the shift receipt to the existing canonical binary output and
actual occurrence counter. The unused header and reduced count are inputs
to this adapter, not magically available machine values. -/
namespace GIR.Complexity.MultiplicityWord
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.BinaryArithmetic
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

private theorem decode_eq_ofDigits (w : List Bool) :
    toNat w = Nat.ofDigits 2 (w.map Bool.toNat) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [BinaryArithmetic.toNat, bitVal, Nat.ofDigits, ih]

theorem restore_binaryNat (u c : Nat) (suffix : List Bool) :
    ∃ r : Receipt,
      restore (Encoding.encodeNat u ++ suffix) (binaryNat c) = some r ∧
      r.word = binaryNat (2^u*c) ∧ r.rest = suffix ∧ r.visits = u+1 := by
  let w := binaryNat c
  let r : Receipt :=
    ⟨if w == [false] then w else List.replicate u false ++ w, suffix, u+1⟩
  have hh : restore (List.replicate u true ++ false :: suffix) w = some r :=
    restore_header u suffix w
  have hw : Canonical w := by
    by_cases hc : c = 0
    · left
      simp [w, hc]
    · right
      exact binaryNat_eq_append_true hc
  have hvalue := restore_value u suffix w r hh
  have hcanonical := restore_canonical u suffix w r hw hh
  have hd : Nat.ofDigits 2 (r.word.map Bool.toNat) = 2^u*c := by
    rw [← decode_eq_ofDigits, hvalue]
    change 2^u * toNat (countWord c) = _
    rw [countWord_toNat]
  refine ⟨r, ?_, eq_binaryNat_of_decode hd hcanonical, rfl, rfl⟩
  simpa [Encoding.encodeNat, List.append_assoc, w] using hh

/-- The adapter is tied to the actual scheduled occurrence counter even
before the geographic leaf correctness theorem is supplied. -/
theorem restore_scheduledOccurrence (a b g n : Nat)
    (f : GIR.CNF.Formula) (c : Nat)
    (hv : GIR.SAT.Occurrence.validInput n f = true)
    (hc : GIR.Counting.countGeographicScheduled a b g (GIR.SAT.Occurrence.reduce n f).n
      (GIR.SAT.Occurrence.reduce n f).formula = some c) :
    ∃ r : Receipt,
      restore (Encoding.encodeNat (GIR.SAT.Occurrence.reduce n f).unused)
        (binaryNat c) = some r ∧
      (GIR.SAT.Occurrence.countWithOccurrenceReduction a b g n f).map binaryNat =
        some r.word ∧ r.rest = [] ∧ r.visits ≤ n+1 := by
  obtain ⟨r, hr, hw, ht, hv'⟩ :=
    restore_binaryNat (GIR.SAT.Occurrence.reduce n f).unused c []
  refine ⟨r, by simpa using hr, ?_, ht, ?_⟩
  · simp [GIR.SAT.Occurrence.countWithOccurrenceReduction, hv, hc, hw]
  · rw [hv']
    unfold GIR.SAT.Occurrence.reduce
    dsimp
    omega

/-- The inherited canonical count-word bound applies to the shifted result
whenever the actual restored count has the ambient model-count bound. -/
theorem restore_binaryNat_bounded (u c n : Nat)
    (h : 2^u*c ≤ 2^n) :
    ∃ r : Receipt,
      restore (Encoding.encodeNat u) (binaryNat c) = some r ∧
      r.word = binaryNat (2^u*c) ∧ r.word.length ≤ n+1 ∧
      r.visits = u+1 := by
  obtain ⟨r, hr, hw, _, hv⟩ := restore_binaryNat u c []
  refine ⟨r, by simpa using hr, hw, ?_, hv⟩
  rw [hw]
  exact binaryNat_length_le h

#print axioms restore_binaryNat
#print axioms restore_scheduledOccurrence
#print axioms restore_binaryNat_bounded
end GIR.Complexity.MultiplicityWord
