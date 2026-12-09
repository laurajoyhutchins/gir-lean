import GIR.Complexity.Machine.OccurrenceFormulaEmit

namespace GIR.Complexity.OccurrenceProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram CounterPrograms StructuredCalls StackRoutines
open SubexpNormalizeProgram (reverseRecordsCmd reverseRecords_eval reverseRecords_budget)

def visitFormulaRow : Code10 :=
  .seq loadRow (.seq runRowAt (.seq seedRowTmp (.seq reverseRow (.seq emitRow seedRow))))

def rawRow {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) : List Bool :=
  Encoding.encodeList rawWord ls
def numberedRow {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat) : List Bool :=
  Encoding.encodeList id (numberedWords ls i)

def formulaRowCost {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat) : Nat :=
  9*(rawRow ls).length+7+(rowCost ls i+1)+2+
    (4+RecordPrograms.budget (fun bits => 5*bits.length+12) (numberedWords ls i).reverse)+
    (8*(numberedRow ls i).length+11)+2

set_option maxHeartbeats 400000 in
/-- Measured complete row service including physical frame parsing, the
literal loop, restoration of its output order, and emission of the row.
Even an empty row becomes one genuine record in the outer accumulator. -/
theorem visitFormulaRow_eval {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat)
    (v p z : Bool) (orig rows : List (List Bool)) (tail : List Bool) :
    ∃ t ≤ formulaRowCost ls i,
      Eval visitFormulaRow t
        (state10 v p z [] [] (List.replicate (2*i) true) [] [] [false]
          (Encoding.encodeList id orig) (Encoding.frame (rawRow ls)++tail) []
          (Encoding.encodeList id rows))
        (state10 false false false [] [] (List.replicate (2*(i+ls.length)) true)
          [] [] [false] (Encoding.encodeList id ((ls.map originalWord).reverse++orig))
          tail [] (Encoding.encodeList id (numberedRow ls i::rows))) := by
  let marks := List.replicate (2*(i+ls.length)) true
  let os := Encoding.encodeList id ((ls.map originalWord).reverse++orig)
  let rs := Encoding.encodeList id rows
  have hl := loadRow_eval v p z (rawRow ls) tail (List.replicate (2*i) true)
    (Encoding.encodeList id orig) rs
  obtain ⟨tr,z',htr,hr⟩ := runRowAt_eval ls i z orig tail rs
  have hs := seedRowTmp_eval true z' marks
    (Encoding.encodeList id (numberedWords ls i).reverse) os tail rs
  obtain ⟨tv,htv,hv⟩ := reverseRow_eval (numberedWords ls i) true z' marks os tail rs
  have he := emitRow_eval (numberedRow ls i) marks os tail rs
  have hf := seedRow_eval marks os tail (true::(Encoding.frame (numberedRow ls i)++rs))
  unfold visitFormulaRow
  refine ⟨_,?_,hl.seq (hr.seq (hs.seq (hv.seq (he.seq hf))))⟩
  unfold formulaRowCost
  omega

#print axioms visitFormulaRow_eval

end GIR.Complexity.OccurrenceProducer
