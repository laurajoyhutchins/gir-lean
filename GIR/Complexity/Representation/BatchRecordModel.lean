import GIR.Complexity.Representation.SignedTotals
import GIR.Complexity.Representation.RecordBudget
import OAI.Algorithms.SubexponentialSAT.ProgramEncoding
import OAI.Algorithms.SubexponentialSAT.BinaryArithmetic
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.CountModel

/-! Shared executable record representation and consumer budget model.
Definitions are moved from the term/batch/stream machine modules without
changing their names or bodies. The machine proofs import this model;
source generation and size analysis need not import those machine proofs. -/
namespace GIR.Complexity
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open BinaryArithmetic ProgramEncoding

structure TermWords where
  negative : Bool
  magnitude : List Bool
  coordinates : List (List Bool)
  deriving DecidableEq, Repr

def TermWords.term (w : TermWords) : Exponent × Int :=
  (w.coordinates.map toNat, if w.negative then -(toNat w.magnitude : Int) else (toNat w.magnitude : Int))

def TermWords.payload (w : TermWords) : List Bool :=
  w.negative :: (Encoding.frame w.magnitude ++ encodeRecords w.coordinates)

theorem TermWords.payload_length (w : TermWords) :
    w.payload.length = 2*w.magnitude.length + 2*(w.coordinates.map List.length).sum + 2*w.coordinates.length + 3 := by
  simp only [TermWords.payload,List.length_cons,List.length_append,Encoding.length_frame,encodeRecords_length]
  omega

/-- Use the caller's chosen binary encoder. Its numeric round-trip is
explicit, and the record parser never invokes that encoder. -/
def termWords (enc : Nat → List Bool) (t : Exponent × Int) : TermWords :=
  ⟨decide (t.2 < 0),enc t.2.natAbs,t.1.map enc⟩

theorem termWords_term (enc : Nat → List Bool) (h : ∀ n, toNat (enc n) = n)
    (t : Exponent × Int) : (termWords enc t).term = t := by
  rcases t with ⟨e,c⟩
  have he : (e.map enc).map toNat = e := by
    induction e with
    | nil => rfl
    | cons n ns ih => simp [h,ih]
  simp only [termWords,TermWords.term,he,h,decide_eq_true_eq]
  cases c <;> simp <;> omega

namespace BatchRecordModel
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

private theorem toNat_eq_digits (bits : List Bool) :
    toNat bits = Nat.ofDigits 2 (bits.map Bool.toNat) := by
  induction bits with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [Nat.ofDigits,ih]

/-- Exact original canonical encoder, independently of a machine proof. -/
theorem binaryNat_toNat (n : Nat) : toNat (binaryNat n) = n := by
  rw [toNat_eq_digits,binaryNat_decode]
end BatchRecordModel

namespace TermMachine

def cost (cap : List Bool) (axis : Nat) (w : TermWords) (L : Nat) : Nat :=
  3*w.payload.length+9*w.magnitude.length+11 +
  ((17*cap.length+52)*((encodeRecords w.coordinates).length+1)+9*(axis+1)+12) +
  (33*(max L w.magnitude.length+1)+34)
end TermMachine

namespace PolynomialMachine

def mass (s : SignedTotals) : Nat := s.positive+s.negative
def remainingMass (ws : List TermWords) : Nat := (ws.map (fun w => w.term.2.natAbs)).sum

def budget (cap : List Bool) (axis K : Nat) (ws : List TermWords) : Nat :=
  IndexedRecordTraversal.budget TermWords.payload (fun w => TermMachine.cost cap axis w (K+1)) ws
end PolynomialMachine

namespace ContractionBatch
open PolynomialMachine (remainingMass)

structure Batch where
  axis : Nat
  terms : List TermWords

def Batch.axisWord (b : Batch) : List Bool := List.replicate (b.axis+1) true
def Batch.payload (b : Batch) : List Bool :=
  Encoding.frame b.axisWord ++ encodeRecords (b.terms.map TermWords.payload)
def Batch.mass (b : Batch) : Nat := remainingMass b.terms
def Batch.value (cap : Nat) (b : Batch) : Int :=
  (((b.terms.map TermWords.term).filter fun t => GIR.Algebra.owner cap t.1 == some b.axis).map Prod.snd).sum

def budget (cap : List Bool) (K : Nat) (b : Batch) : Nat :=
  8*(b.axis+1)+10+PolynomialMachine.budget cap b.axis K b.terms
end ContractionBatch

namespace ContractionStream
open ContractionBatch (Batch)

def remaining (bs : List Batch) : Nat := (bs.map Batch.mass).sum

def callbackBudget (cap : List Bool) (K : Nat) (b : Batch) : Nat :=
  3*b.payload.length+4+ContractionBatch.budget cap K b
def budget (cap : List Bool) (K : Nat) (bs : List Batch) : Nat :=
  IndexedRecordTraversal.budget Batch.payload (callbackBudget cap K) bs
end ContractionStream

#print axioms TermWords.payload_length
#print axioms termWords_term
#print axioms BatchRecordModel.binaryNat_toNat
end GIR.Complexity
