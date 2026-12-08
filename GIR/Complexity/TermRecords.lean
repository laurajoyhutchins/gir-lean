import GIR.Complexity.OwnedScanFold
import OAI.Algorithms.SubexponentialSAT.ProgramEncoding
import OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

/-! A complete term payload contains a sign bit, a framed magnitude, and
all framed binary coordinates in original order. Neither the axis nor an
ownership certificate is part of the record. -/
namespace GIR.Complexity
open GIR.Counting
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

def readTermWords : List Bool → Option TermWords
  | [] => none
  | sign :: rest => do
    let (mag, tail) ← Encoding.readFrame rest
    let (coords, suffix) ← readRecords tail
    if suffix.isEmpty then some ⟨sign,mag,coords⟩ else none

@[simp] theorem readTermWords_payload (w : TermWords) : readTermWords w.payload = some w := by
  cases w
  simp [TermWords.payload,readTermWords]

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

/-- Refuse a malformed record. Selection is computed from all decoded
coordinates at the supplied runtime axis, never from an input flag. -/
def termStep (cap axis : Nat) (s : SignedTotals) (bits : List Bool) : Option SignedTotals := do
  let w ← readTermWords bits
  let t := w.term
  pure (if ownerScan cap axis t.1 then s.addInt t.2 else s)

theorem termStep_payload (cap axis : Nat) (s : SignedTotals) (w : TermWords) :
    termStep cap axis s w.payload = some (if ownerScan cap axis w.term.1 then s.addInt w.term.2 else s) := by
  simp [termStep]

def scanRecords (cap axis : Nat) (records : List (List Bool)) (s : SignedTotals) : Option SignedTotals :=
  records.foldlM (termStep cap axis) s

def scanPolynomial (cap axis : Nat) (bits : List Bool) (s : SignedTotals) : Option SignedTotals := do
  let (records, suffix) ← readRecords bits
  if suffix.isEmpty then scanRecords cap axis records s else none

theorem scanRecords_payloads (cap axis : Nat) (ws : List TermWords) (s : SignedTotals) :
    scanRecords cap axis (ws.map TermWords.payload) s = some (ownedScanFold cap axis (ws.map TermWords.term) s) := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [scanRecords,List.map_cons,List.foldlM_cons,termStep_payload,ownedScanFold,List.foldl_cons]
    exact ih _

theorem scanPolynomial_payloads (cap axis : Nat) (ws : List TermWords) (s : SignedTotals) :
    scanPolynomial cap axis (encodeRecords (ws.map TermWords.payload)) s = some (ownedScanFold cap axis (ws.map TermWords.term) s) := by
  simp [scanPolynomial,scanRecords_payloads]

theorem scanPolynomial_exact (enc : Nat → List Bool) (h : ∀ n, toNat (enc n) = n)
    (cap axis : Nat) (p : Poly) (s : SignedTotals) :
    scanPolynomial cap axis (encodeRecords ((p.map (termWords enc)).map TermWords.payload)) s = some (ownedTotals cap axis p s) := by
  rw [scanPolynomial_payloads,ownedScanFold_eq]
  have he : (p.map (termWords enc)).map TermWords.term = p := by
    induction p with
    | nil => rfl
    | cons t ts ih => simp [termWords_term enc h,ih]
  rw [he]

example : scanPolynomial 2 1 (encodeRecords (([⟨true,[true,true],[[true,true],[false,true]]⟩, ⟨false,[true,true],[[false,true],[false]]⟩,⟨false,[true],[[true,true],[false]]⟩] : List TermWords).map TermWords.payload)) ⟨0,0⟩ = some ⟨1,3⟩ := by decide
example : readTermWords [false,true] = none := by decide
example : readTermWords (TermWords.payload ⟨false,[true],[]⟩ ++ [true]) = none := by decide
example : scanPolynomial 0 0 (encodeRecords [[false,true]]) ⟨0,0⟩ = none := by decide

#print axioms readTermWords_payload
#print axioms TermWords.payload_length
#print axioms termWords_term
#print axioms termStep_payload
#print axioms scanRecords_payloads
#print axioms scanPolynomial_payloads
#print axioms scanPolynomial_exact
end GIR.Complexity
