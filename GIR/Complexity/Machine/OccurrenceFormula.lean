import GIR.Complexity.Machine.OccurrenceFormulaRow

namespace GIR.Complexity.OccurrenceProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram CounterPrograms StructuredCalls StackRoutines
open SubexpNormalizeProgram (reverseRecordsCmd reverseRecords_eval reverseRecords_budget)

private def popFormulaTag : Code10 := atom10 (.pop 7 0 1)

private theorem popFormulaTag_eval (tag v p z : Bool)
    (marks orig tail rows : List Bool) :
    Eval popFormulaTag 1
      (state10 v p z [] [] marks [] [] [false] orig (tag::tail) [] rows)
      (state10 tag true z [] [] marks [] [] [false] orig tail [] rows) := by
  apply Eval.base
  have h := StructuredProgram.Eval.atom (.pop (7 : Fin 10) (0 : Fin 3) 1)
    (state10 v p z [] [] marks [] [] [false] orig (tag::tail) [] rows)
  convert h using 1
  apply congrArg₂ StructuredProgram.State.mk
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

def formulaLoop : Code10 := .while 0 (.seq visitFormulaRow popFormulaTag)
def visitFormula : Code10 := .seq popFormulaTag formulaLoop

def numberedRows {n : Nat} : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) → Nat → List (List Bool)
  | [],_ => []
  | row::rest,i => numberedRow row i :: numberedRows rest (i+row.length)

def formulaCost {n : Nat} : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) → Nat → Nat
  | [],_ => 2
  | row::rest,i => formulaRowCost row i + formulaCost rest (i+row.length)+2

private def formulaCursor {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (suffix : List Bool) : List Bool :=
  match F with
  | [] => suffix
  | row::rest => Encoding.frame (rawRow row)++Encoding.encodeList rawRow rest++suffix

private theorem formulaLoop_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (i : Nat) (z : Bool) (suffix : List Bool) (orig rows : List (List Bool)) :
    ∃ t z', t+1 ≤ formulaCost F i ∧
      Eval formulaLoop t
        (state10 (!F.isEmpty) true z [] [] (List.replicate (2*i) true) [] [] [false]
          (Encoding.encodeList id orig) (formulaCursor F suffix) [] (Encoding.encodeList id rows))
        (state10 false true z' [] [] (List.replicate (2*(i+F.flatten.length)) true)
          [] [] [false] (Encoding.encodeList id ((F.flatten.map originalWord).reverse++orig))
          suffix [] (Encoding.encodeList id ((numberedRows F i).reverse++rows))) := by
  induction F generalizing i z orig rows with
  | nil => exact ⟨1,z,by simp [formulaCost],Eval.while_false rfl⟩
  | cons row F ih =>
    let tail := Encoding.encodeList rawRow F++suffix
    let os := (row.map originalWord).reverse++orig
    let rs := numberedRow row i::rows
    obtain ⟨t,ht,hrow⟩ := visitFormulaRow_eval row i true true z orig rows tail
    have hpop : Eval popFormulaTag 1
        (state10 false false false [] [] (List.replicate (2*(i+row.length)) true) [] [] [false]
          (Encoding.encodeList id os) tail [] (Encoding.encodeList id rs))
        (state10 (!F.isEmpty) true false [] [] (List.replicate (2*(i+row.length)) true) [] [] [false]
          (Encoding.encodeList id os) (formulaCursor F suffix) [] (Encoding.encodeList id rs)) := by
      cases F with
      | nil => exact popFormulaTag_eval false false false false _ _ suffix _
      | cons r rest =>
        simpa only [tail,formulaCursor,List.isEmpty_cons,Bool.not_false,Encoding.encodeList,
          List.cons_append,List.append_assoc] using
          popFormulaTag_eval true false false false _ _
            (Encoding.frame (rawRow r)++Encoding.encodeList rawRow rest++suffix) _
    obtain ⟨u,z',hu,hloop⟩ := ih (i+row.length) false os rs
    have h := Eval.while_true (test := (0 : Fin 3)) rfl (hrow.seq hpop) hloop
    refine ⟨t+1+u+1,z',?_,?_⟩
    · simp only [formulaCost] at *; omega
    · simpa only [formulaLoop,formulaCursor,List.isEmpty_cons,Bool.not_false,numberedRows,
        List.flatten_cons,List.length_append,List.map_append,List.reverse_append,
        List.reverse_cons,List.append_assoc,List.singleton_append,os,rs,tail,Nat.add_assoc] using h

/-- Traverse the actual nested body word. All original rows, including
empty ones, are emitted in reverse record order; the original ID list
uses precisely the same occurrence order. The later group scan and
final reversal consume these physical outputs. -/
theorem visitFormula_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (i : Nat) (v p z : Bool) (suffix : List Bool) (orig rows : List (List Bool)) :
    ∃ t z', t ≤ formulaCost F i ∧
      Eval visitFormula t
        (state10 v p z [] [] (List.replicate (2*i) true) [] [] [false]
          (Encoding.encodeList id orig) (Encoding.encodeList rawRow F++suffix) []
          (Encoding.encodeList id rows))
        (state10 false true z' [] [] (List.replicate (2*(i+F.flatten.length)) true)
          [] [] [false] (Encoding.encodeList id ((F.flatten.map originalWord).reverse++orig))
          suffix [] (Encoding.encodeList id ((numberedRows F i).reverse++rows))) := by
  have hpop : Eval popFormulaTag 1
      (state10 v p z [] [] (List.replicate (2*i) true) [] [] [false]
        (Encoding.encodeList id orig) (Encoding.encodeList rawRow F++suffix) []
        (Encoding.encodeList id rows))
      (state10 (!F.isEmpty) true z [] [] (List.replicate (2*i) true) [] [] [false]
        (Encoding.encodeList id orig) (formulaCursor F suffix) [] (Encoding.encodeList id rows)) := by
    cases F with
    | nil => exact popFormulaTag_eval false v p z _ _ suffix _
    | cons row rest =>
      simpa only [formulaCursor,List.isEmpty_cons,Bool.not_false,Encoding.encodeList,
        List.cons_append,List.append_assoc] using
        popFormulaTag_eval true v p z _ _
          (Encoding.frame (rawRow row)++Encoding.encodeList rawRow rest++suffix) _
  obtain ⟨t,z',ht,h⟩ := formulaLoop_eval F i z suffix orig rows
  exact ⟨1+t,z',by omega,hpop.seq h⟩

#print axioms visitFormula_eval

end GIR.Complexity.OccurrenceProducer
