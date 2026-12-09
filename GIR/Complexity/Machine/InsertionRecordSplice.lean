import GIR.Complexity.Machine.ProducerFrameMachine
import GIR.Complexity.Polynomial.InsertionCursor

/-! The measured terminal splice of a sparse insertion cursor. A reversed
inspected is on stack 0, a canonical replacement magnitude on stack 1, an
encoded untouched suffix on stack 2, and a reversed replacement payload
on stack 3. The command itself decides cancellation, consumes the payload,
and restores the inspected in forward order. Earlier scan and payload
construction are separate measured obligations. -/
namespace GIR.Complexity.InsertionRecordSplice
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic ProgramEncoding
open SubexpNormalizeProgram (filterState emitIfSelected emitIfSelected_eval
  emitIfSelectedSteps emitIfSelected_steps_le reverseRecordsCmd
  reverseRecords_eval reverseRecords_budget)

abbrev Data := StructuredProgram.State 3 4
abbrev Code := Cmd 3 4

def atom (a : StructuredProgram.Atom 3 4) : Code := .base (.atom a)

/-- Inspect the first magnitude bit and whether a second bit exists.
Canonical binary zero is exactly [false]. Restore the inspected bit
before the actual selected-record branch. -/
def selectNonzero : Code :=
  .seq (atom (.pop 1 0 1))
    (.seq (atom (.peek 1 2 1))
      (.seq (atom (.bor 2 0 1)) (atom (.push 1 0))))

theorem selectNonzero_eval (m : Nat) (inspected suffix payload : List Bool)
    (v p flag : Bool) :
    ∃ v' p', Eval selectNonzero 4
      (filterState v p flag inspected (binaryNat m) suffix payload)
      (filterState v' p' (decide (m ≠ 0)) inspected (binaryNat m) suffix payload) := by
  have hn := binaryNat_ne_nil m
  cases hw : binaryNat m with
  | nil => exact (hn hw).elim
  | cons bit tail =>
    have htest : (bit || !tail.isEmpty) = decide (m ≠ 0) := by
      have hv := BatchRecordModel.binaryNat_toNat m
      rw [hw] at hv
      cases tail with
      | nil =>
        cases bit <;> simp [BinaryArithmetic.toNat,bitVal] at hv ⊢ <;> omega
      | cons j js =>
        have hm : m ≠ 0 := by intro h; rw [h,binaryNat_zero] at hw; cases hw
        simp [hm]
    let d := filterState v p flag inspected (bit::tail) suffix payload
    let a := (StructuredProgram.Atom.pop 1 0 1).eval d
    let b := (StructuredProgram.Atom.peek 1 2 1).eval a
    let c := (StructuredProgram.Atom.bor 2 0 1).eval b
    let e := (StructuredProgram.Atom.push 1 0).eval c
    have he : Eval selectNonzero 4 d e :=
      (Eval.base (StructuredProgram.Eval.atom _ d)).seq
        ((Eval.base (StructuredProgram.Eval.atom _ a)).seq
          ((Eval.base (StructuredProgram.Eval.atom _ b)).seq
            (Eval.base (StructuredProgram.Eval.atom _ c))))
    have hp : tail.head?.isSome = !tail.isEmpty := by cases tail <;> rfl
    have heq : e = filterState bit (!tail.isEmpty) (decide (m ≠ 0))
        inspected (bit::tail) suffix payload := by
      apply congrArg₂ StructuredProgram.State.mk
      · funext i
        fin_cases i <;> simp [e,c,b,a,d,filterState,StructuredProgram.Atom.eval,
          StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,hp,← htest]
      · funext i
        fin_cases i <;> simp [e,c,b,a,d,filterState,StructuredProgram.Atom.eval,
          StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs]
    rw [heq] at he
    exact ⟨bit,!tail.isEmpty,he⟩

def command : Code := .seq selectNonzero (.seq emitIfSelected reverseRecordsCmd)

def splice (m : Nat) (inspected : List (List Bool)) (replacement : List Bool)
    (suffix : List (List Bool)) : List (List Bool) :=
  inspected.reverse ++ (if m = 0 then suffix else replacement::suffix)

/-- A single fixed command performs cancellation or replacement, then
reverses the inspected inspected onto the untouched suffix. It never scans
the suffix, including its duplicate keys and zero terms. -/
theorem command_eval (m : Nat) (inspected suffix : List (List Bool))
    (replacement trailer : List Bool) (v p flag : Bool) :
    ∃ t ≤ 10*(encodeRecords inspected).length+5*replacement.length+16,
      Eval command t
        (filterState v p flag (encodeRecords inspected++trailer) (binaryNat m)
          (encodeRecords suffix) replacement.reverse)
        (filterState false true false trailer (binaryNat m)
          (encodeRecords (splice m inspected replacement suffix)) []) := by
  obtain ⟨v',p',hselect⟩ := selectNonzero_eval m (encodeRecords inspected++trailer)
    (encodeRecords suffix) replacement.reverse v p flag
  let keep := decide (m ≠ 0)
  let acc := if m = 0 then suffix else replacement::suffix
  have hemit := emitIfSelected_eval keep replacement (encodeRecords inspected++trailer)
    (binaryNat m) (encodeRecords suffix) v' p'
  have hout : (if keep then true :: (Encoding.frame replacement ++ encodeRecords suffix)
      else encodeRecords suffix) = encodeRecords acc := by
    by_cases h : m = 0 <;> simp [keep,acc,h,encodeRecords,Encoding.encodeList]
  rw [hout] at hemit
  obtain ⟨t,ht,hrev⟩ := reverseRecords_eval inspected acc trailer (binaryNat m) false true false
  have hrev' : Eval reverseRecordsCmd t
      (filterState false true false (encodeRecords inspected++trailer) (binaryNat m) (encodeRecords acc) [])
      (filterState false true false trailer (binaryNat m) (encodeRecords (splice m inspected replacement suffix)) []) := by
    exact hrev
  have htime := emitIfSelected_steps_le keep replacement
  rw [reverseRecords_budget] at ht
  have hlen := encodeRecords_length inspected
  refine ⟨4+(emitIfSelectedSteps keep replacement+t),by omega,?_⟩
  exact hselect.seq (hemit.seq hrev')

def records (p : Poly) : List (List Bool) :=
  (p.map (termWords binaryNat)).map TermWords.payload

/-- At the actual first matching key, the remaining cursor operation is
exactly this splice. Zero sums drop the matching record. No duplicate
later key or coefficient is recomputed or silently removed. -/
theorem matched_eval (e : Exponent) (c v : Int) (rev rest : Poly)
    (trailer : List Bool) (r s flag : Bool) :
    ∃ t ≤ 10*(encodeRecords (records rev)).length+
        5*(termWords binaryNat (e,c+v)).payload.length+16,
      Eval command t
        (filterState r s flag (encodeRecords (records rev)++trailer)
          (binaryNat (c+v).natAbs) (encodeRecords (records rest))
          (termWords binaryNat (e,c+v)).payload.reverse)
        (filterState false true false trailer (binaryNat (c+v).natAbs)
          (encodeRecords (records (InsertionCursor.scan e c rev ((e,v)::rest)))) []) := by
  have h := command_eval (c+v).natAbs (records rev) (records rest)
    (termWords binaryNat (e,c+v)).payload trailer r s flag
  have he : splice (c+v).natAbs (records rev) (termWords binaryNat (e,c+v)).payload
      (records rest) = records (InsertionCursor.scan e c rev ((e,v)::rest)) := by
    by_cases hz : c+v = 0
    · simp [splice,records,InsertionCursor.scan,hz,List.map_reverse,List.map_append]
    · have hnat : (c+v).natAbs ≠ 0 := by simpa using hz
      simp [splice,records,InsertionCursor.scan,hz,hnat,List.map_reverse,List.map_append]
  rw [he] at h
  exact h

/-- The no-match terminal case appends the incoming coefficient, or
leaves the inspected inspected alone if that coefficient is zero. -/
theorem exhausted_eval (e : Exponent) (c : Int) (rev : Poly)
    (trailer : List Bool) (r s flag : Bool) :
    ∃ t ≤ 10*(encodeRecords (records rev)).length+
        5*(termWords binaryNat (e,c)).payload.length+16,
      Eval command t
        (filterState r s flag (encodeRecords (records rev)++trailer)
          (binaryNat c.natAbs) (encodeRecords [])
          (termWords binaryNat (e,c)).payload.reverse)
        (filterState false true false trailer (binaryNat c.natAbs)
          (encodeRecords (records (InsertionCursor.scan e c rev []))) []) := by
  have h := command_eval c.natAbs (records rev) []
    (termWords binaryNat (e,c)).payload trailer r s flag
  have he : splice c.natAbs (records rev) (termWords binaryNat (e,c)).payload [] =
      records (InsertionCursor.scan e c rev []) := by
    by_cases hz : c = 0
    · simp [splice,records,InsertionCursor.scan,hz,List.map_reverse,List.map_append]
    · have hnat : c.natAbs ≠ 0 := by simpa using hz
      simp [splice,records,InsertionCursor.scan,hz,hnat,List.map_reverse,List.map_append]
  rw [he] at h
  exact h

def program := compiled command 0 2

#print axioms selectNonzero_eval
#print axioms command_eval
#print axioms matched_eval
#print axioms exhausted_eval
end GIR.Complexity.InsertionRecordSplice
