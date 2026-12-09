import GIR.Complexity.Machine.OccurrenceRowProducer

namespace GIR.Complexity.OccurrenceReductionMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines
open SubexpNormalizeProgram (filterState reverseRecords_eval reverseRecords_budget)
open OccurrenceGroupProducer (groupWords scanCost)
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

def setupCommand : Code :=
  sequence [seed 5,seed 6,seed 9,rowProducer,seed 10,
    reverseRecordsAt originalsReversePorts,seed 12,seed 22,nextVariableTag]

def finishCommand : Code :=
  sequence [seed 31,reverseRecordsAt rowsReversePorts,clear 5,clear 12]

set_option maxHeartbeats 5000000 in
/-- The raw body and ambient header alone suffice for the initial
boundary. All rows, identifiers, the occurrence counter, initial query
and marker terminator are physically produced. -/
theorem setup_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (B : Nat) (hn : n ≤ B) (hq : F.flatten.length ≤ B) :
    ∃ t e, t ≤ 500*(B+1)*(F.flatten.length+F.length+1) ∧
      Eval setupCommand t (inputState n (Encoding.encodeList rawRow F)) e ∧
      e.stacks 9 = Encoding.encodeList id (numberedRows F 0).reverse ∧
      e.stacks 10 = Encoding.encodeList id (originalRecords F) ∧
      e.stacks 2 = List.replicate (2*F.flatten.length) true ∧
      e.stacks 12 = Encoding.encodeNat 0 ∧ e.stacks 11 = variableCursor n ∧
      e.regs 8 = decide (0 < n) ∧ e.stacks 22 = [false] ∧
      e.stacks 5 = [false] ∧ e.stacks 31 = [] ∧ e.stacks 17 = [] ∧
      variableScratch e := by
  let d := inputState n (Encoding.encodeList rawRow F)
  let a := pushed d 5 false
  let b := pushed a 6 false
  let c := pushed b 9 false
  have ha := writeBit_eval d 5 false
  have hb := writeBit_eval a 6 false
  have hc := writeBit_eval b 9 false
  obtain ⟨tr,u,htr,hr,hus⟩ := rowProducer_eval F c B hn hq
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
  let v := pushed u 10 false
  have hv := writeBit_eval u 10 false
  obtain ⟨ts,w,hts,hw,hws,hwr⟩ := reverseAt_eval originalsReversePorts v
    (originalRecords F).reverse [] []
    (by change v.stacks 6 = Encoding.encodeList id (originalRecords F).reverse ++ []; simp [v,pushed,hus])
    (by change v.stacks 10 = Encoding.encodeList id []; simp [v,pushed,hus,c,b,a,d,inputState,Encoding.encodeList])
    (by change v.stacks 4 = []; simp [v,pushed,hus,c,b,a,d,inputState])
  change w.stacks = Function.update (Function.update v.stacks 6 []) 10
    (Encoding.encodeList id ((originalRecords F).reverse.reverse++[])) at hws
  simp only [List.reverse_reverse,List.append_nil] at hws
  let x := pushed w 12 false
  let y := pushed x 22 false
  have hx := writeBit_eval w 12 false
  have hy := writeBit_eval x 22 false
  have hy11 : y.stacks 11 = Encoding.encodeNat n := by
    simp [y,x,pushed,hws,v,hus,c,b,a,d,inputState]
  let e := poppedVariableTag y n
  have he := nextVariableTag_eval y n hy11
  have hall := ha.seq (hb.seq (hc.seq (hr.seq (hv.seq (hw.seq (hx.seq
    (hy.seq (he.seq (.base (.skip _))))))))))
  refine ⟨_,e,?_,hall,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨hlen,hsizes⟩ := originalRecords_sizes F hn
    have hrev := reverseCost_le (originalRecords F).reverse (B+1)
      (by intro w hw; exact hsizes w (by simpa using hw))
    simp only [List.length_reverse,hlen] at hrev
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
    omega
  all_goals try simp [e,poppedVariableTag,y,x,pushed,hws,v,hus,c,b,a,d,inputState,
    readRegs,Encoding.encodeNat]
  · intro j hj
    have h9 : j ≠ 9 := by intro h; subst j; simp at hj
    have h10 : j ≠ 10 := by intro h; subst j; simp at hj
    have h11 : j ≠ 11 := by intro h; subst j; simp at hj
    have h12 : j ≠ 12 := by intro h; subst j; simp at hj
    have h22 : j ≠ 22 := by intro h; subst j; simp at hj
    have h6 : j ≠ 6 := by intro h; subst j; simp at hj
    have h7 : j ≠ 7 := by intro h; subst j; simp at hj
    have h5 : j ≠ 5 := by intro h; subst j; simp at hj
    have h2 : j ≠ 2 := by intro h; subst j; simp at hj
    simp [e,poppedVariableTag,y,x,pushed,hws,v,hus,c,b,a,d,inputState,
      h9,h10,h11,h12,h22,h6,h7,h5,h2]

end GIR.Complexity.OccurrenceReductionMachine

