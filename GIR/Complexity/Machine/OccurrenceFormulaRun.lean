import GIR.Complexity.Machine.OccurrenceFormulaLoad

namespace GIR.Complexity.OccurrenceProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram CounterPrograms StructuredCalls StackRoutines
open SubexpNormalizeProgram (reverseRecordsCmd reverseRecords_eval reverseRecords_budget)

def runRowAt : Code10 := lift10 visitRow 0 5 rowPorts
set_option maxHeartbeats 400000 in
theorem runRowAt_eval {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat)
    (z : Bool) (orig : List (List Bool)) (tail rows : List Bool) :
    ∃ t z', t ≤ rowCost ls i+1 ∧
      Eval runRowAt t
        (state10 false false z (Encoding.encodeList rawWord ls) []
          (List.replicate (2*i) true) [] [] [false] (Encoding.encodeList id orig) tail [] rows)
        (state10 false true z' [] [] (List.replicate (2*(i+ls.length)) true)
          [] [] (Encoding.encodeList id (numberedWords ls i).reverse)
          (Encoding.encodeList id ((ls.map originalWord).reverse++orig)) tail [] rows) := by
  obtain ⟨t,z',ht,h⟩ := visitRow_eval ls i false false z [] [] orig
  simp only [List.append_nil] at h
  refine ⟨t+1,z',by omega,?_⟩
  unfold runRowAt
  apply lift10_eval (c := visitRow) h 0 5 rowPorts
  · apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> rfl
  · apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id rowPorts.injective
    · intro j; rfl
    · intro j hj; exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj; fin_cases j <;> first
      | rfl
      | exact False.elim (hj ⟨0,rfl⟩)
      | exact False.elim (hj ⟨1,rfl⟩)
      | exact False.elim (hj ⟨2,rfl⟩)
      | exact False.elim (hj ⟨3,rfl⟩)
      | exact False.elim (hj ⟨4,rfl⟩)
      | exact False.elim (hj ⟨5,rfl⟩)
      | exact False.elim (hj ⟨6,rfl⟩)

end GIR.Complexity.OccurrenceProducer
