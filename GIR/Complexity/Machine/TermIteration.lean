import GIR.Complexity.Machine.TermFoldBridge
import OAI.Algorithms.SubexponentialSAT.RecordPrograms

/-! The recovered iterator can compose a measured term callback without
losing order or turning a failed decode into zero. The callback itself
must be implemented and its contract proved separately. -/
namespace GIR.Complexity
open OAI.Algorithms.SubexponentialSAT
open StructuredCalls BitProgram ProgramEncoding

def termEffect {r s : Nat} (cap axis : Nat) (measure : State r s → SignedTotals)
    (bits : List Bool) (a b : State r s) : Prop :=
  termStep cap axis (measure a) bits = some (measure b)

/-- All terms are visited, even rejected ownership candidates. The
never-stop flag is the iterator's control flag, NOT an owner bit.
The explicit measured contract is the remaining machine obligation. -/
theorem termIteration_eval {r s : Nat}
    (ports : RecordPrograms.Ports r s) (callback : Cmd r s)
    (cap axis : Nat) (measure : State r s → SignedTotals)
    (cost : List Bool → Nat) (inv : State r s → Prop)
    (contract : RecordPrograms.CallbackContractWithOn ports callback
      (fun _ => false) cost inv (termEffect cap axis measure)
      (fun bits => ∃ w : TermWords, bits = w.payload))
    (ws : List TermWords) (base : State r s) (valid : inv base)
    (v pr f : Bool) (suffix : List Bool) :
    ∃ t next, t ≤ 3 + RecordPrograms.budget cost (ws.map TermWords.payload) ∧
      inv next ∧
      measure next = ownedScanFold cap axis (ws.map TermWords.term) (measure base) ∧
      Eval (RecordPrograms.iterate ports callback) t
        (RecordPrograms.state ports base v pr f
          (encodeRecords (ws.map TermWords.payload) ++ suffix) [])
        (RecordPrograms.state ports next false true false suffix []) := by
  let records := ws.map TermWords.payload
  have hv : ∀ bits ∈ records, ∃ w : TermWords, bits = w.payload := by
    intro bits hb
    obtain ⟨w,_,hw⟩ := List.mem_map.mp hb
    exact ⟨w,hw.symm⟩
  obtain ⟨t,next,ht,hn,hvis,he⟩ := RecordPrograms.iterate_run_with_on ports callback
    (fun _ => false) cost inv (termEffect cap axis measure)
    (fun bits => ∃ w : TermWords, bits = w.payload) contract
    records suffix base hv valid v pr f
  have hm := RecordPrograms.Visits.fold_of_false hvis
    (by intro bits hb; rfl)
    (fun d => some (measure d)) (optionalTermStep cap axis)
    (by intro bits a b hab; simpa [optionalTermStep,termEffect] using hab.symm)
  rw [termFoldBridge,show records = ws.map TermWords.payload from rfl,scanRecords_payloads] at hm
  have hAny : records.any (fun _ => false) = false := by
    induction records with
    | nil => rfl
    | cons b bs ih => simp [ih]
  have hUnread : RecordPrograms.unread (fun _ => false) records suffix = suffix := by
    induction records with
    | nil => rfl
    | cons b bs ih => simp [RecordPrograms.unread,ih]
  rw [hAny,hUnread] at he
  exact ⟨t,next,ht,hn,Option.some.inj hm,he⟩

#print axioms termIteration_eval
end GIR.Complexity
