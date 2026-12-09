import GIR.Complexity.Machine.OccurrenceReductionSetup

namespace GIR.Complexity.OccurrenceReductionMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines
open SubexpNormalizeProgram (filterState reverseRecords_eval reverseRecords_budget)
open OccurrenceGroupProducer (groupWords scanCost)
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

set_option maxHeartbeats 3000000 in
/-- Final physical stable reversal and cleanup. The exact trace is
bounded by the serialized record-list cost and current query width. -/
theorem finish_eval (d : Data) (records : List (List Bool))
    (h9 : d.stacks 9 = Encoding.encodeList id records.reverse)
    (h31 : d.stacks 31 = []) (h17 : d.stacks 17 = [])
    (h5 : d.stacks 5 = [false]) (h12 : d.stacks 12 = Encoding.encodeNat 0 ∨
      ∃ n : Nat, d.stacks 12 = Encoding.encodeNat n) :
    ∃ t e, t ≤ 4+RecordPrograms.budget (fun bits => 5*bits.length+12) records.reverse+
      2*(d.stacks 12).length+10 ∧ Eval finishCommand t d e ∧
      e.stacks 31 = Encoding.encodeList id records ∧
      (∀ j : Fin 32, j ≠ 9 → j ≠ 31 → j ≠ 5 → j ≠ 12 → e.stacks j = d.stacks j) := by
  let a := pushed d 31 false
  have ha := writeBit_eval d 31 false
  obtain ⟨t,b,ht,hb,hbs,hbr⟩ := reverseAt_eval rowsReversePorts a records.reverse [] []
    (by change a.stacks 9 = Encoding.encodeList id records.reverse ++ []; simp [a,pushed,h9])
    (by change a.stacks 31 = Encoding.encodeList id []; simp [a,pushed,h31,Encoding.encodeList])
    (by change a.stacks 17 = []; simp [a,pushed,h17])
  change b.stacks = Function.update (Function.update a.stacks 9 []) 31
    (Encoding.encodeList id (records.reverse.reverse++[])) at hbs
  simp only [List.reverse_reverse,List.append_nil] at hbs
  let c := cleared b 5
  let e := cleared c 12
  have hc := clear_eval b 5
  have he := clear_eval c 12
  have hbl : b.stacks 5 = [false] := by simp [hbs,a,pushed,h5]
  have hcl : c.stacks 12 = d.stacks 12 := by simp [c,cleared,clearStacks,hbs,a,pushed]
  refine ⟨_,e,?_,ha.seq (hb.seq (hc.seq (he.seq (.base (.skip _))))),?_,?_⟩
  · rw [hbl,hcl]
    simp only [List.length_singleton]
    omega
  · simp [e,c,cleared,clearStacks,hbs]
  · intro j h9 h31 h5 h12
    simp [e,c,cleared,clearStacks,hbs,a,pushed,h9,h31,h5,h12]

#print axioms finish_eval

end GIR.Complexity.OccurrenceReductionMachine
