import GIR.Complexity.Machine.OccurrenceCycleBudget

namespace GIR.Complexity.OccurrenceReductionMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines
open SubexpNormalizeProgram (filterState reverseRecords_eval reverseRecords_budget)
open OccurrenceGroupProducer (groupWords scanCost)
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

theorem startupLoopFinish_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (B : Nat) (hn : n ≤ B) (hsize : F.flatten.length+F.length ≤ B) :
    ∃ t e, t ≤ 3000*(B+1)^4 ∧
      Eval command t (inputState n (Encoding.encodeList rawRow F)) e ∧
      e.stacks 31 = Encoding.encodeList id
        (numberedRows F 0++variableCycles (originalRecords F) 0 n) ∧
      e.stacks 22 = (usedMarks (originalRecords F) 0 n).reverse++[false] ∧
      e.stacks 2 = List.replicate (2*F.flatten.length) true ∧
      e.stacks 10 = Encoding.encodeList id (originalRecords F) := by
  obtain ⟨ts,a,hs,ha,ha9,ha10,ha2,ha12,ha11,ha8,ha22,ha5,ha31,ha17,has⟩ :=
    setup_eval F B hn (by omega)
  obtain ⟨hol,how⟩ := originalRecords_sizes F hn
  obtain ⟨tl,b,hl,hb,hb9,hb22,hb10,hb12,hb11,hb8,hbs,hbf⟩ :=
    variableLoop_eval a (originalRecords F) (numberedRows F 0).reverse 0 n B
      (by omega) (by omega) how ha10 ha12 ha11 ha8 ha9 has
  let records := numberedRows F 0++variableCycles (originalRecords F) 0 n
  have hb9' : b.stacks 9 = Encoding.encodeList id records.reverse := by
    simpa [records,List.reverse_append] using hb9
  obtain ⟨tf,e,hf,he,he31,hef⟩ := finish_eval b records hb9'
    ((hbf 31 (by decide) (by decide) (by decide) (by decide)).trans ha31)
    ((hbf 17 (by decide) (by decide) (by decide) (by decide)).trans ha17)
    ((hbf 5 (by decide) (by decide) (by decide) (by decide)).trans ha5)
    (Or.inr ⟨n,by simpa using hb12⟩)
  have hwhole : Eval command (ts+(tl+tf))
      (inputState n (Encoding.encodeList rawRow F)) e := by
    unfold command
    apply sequence_append_eval
      [seed 5,seed 6,seed 9,rowProducer,seed 10,reverseRecordsAt originalsReversePorts,
        seed 12,seed 22,nextVariableTag]
      [.while 8 visitVariable,seed 31,reverseRecordsAt rowsReversePorts,clear 5,clear 12]
      ha
    exact hb.seq he
  refine ⟨_,e,?_,hwhole,he31,?_,?_,?_⟩
  · let X := B+1
    have hx : 0 < X := by dsimp [X]; omega
    have hs' : ts ≤ 500*X^2 := by
      have hh := Nat.mul_le_mul_left (500*X) (show F.flatten.length+F.length+1 ≤ X by dsimp [X]; omega)
      calc
        ts ≤ 500*X*(F.flatten.length+F.length+1) := hs
        _ ≤ 500*X*X := hh
        _ = _ := by ring
    have hl' : tl ≤ 1102*X^3 := by
      have hq : (originalRecords F).length+1 ≤ X := by dsimp [X]; omega
      have h1 := Nat.mul_le_mul_left (1100*X) hq
      have h2 := Nat.mul_le_mul (Nat.add_le_add_right h1 1) (show n ≤ X by dsimp [X]; omega)
      have hx2 : 1 ≤ X^2 := by exact Nat.one_le_pow _ _ hx
      have hxp : X ≤ X^3 := by simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 3)
      change tl ≤ 1102*X^3
      calc
        tl ≤ (1100*X*((originalRecords F).length+1)+1)*n+1 := hl
        _ ≤ (1100*X*X+1)*X+1 := Nat.add_le_add_right h2 1
        _ ≤ _ := by nlinarith
    have hr := finalReversal_polynomial F hn hsize
    change 4+RecordPrograms.budget (fun bits => 5*bits.length+12) records.reverse ≤ 300*X^4 at hr
    have hwidth : (b.stacks 12).length ≤ X := by
      rw [hb12,Encoding.length_encodeNat,Nat.zero_add]
      dsimp [X]; omega
    have hf' : tf ≤ 300*X^4+2*X+10 := by
      change tf ≤ _
      omega
    have hX2 : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
    have hX3 : X^3 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
    have hX1 : X ≤ X^4 := by simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 4)
    have hX0 : 1 ≤ X^4 := by exact Nat.one_le_pow _ _ hx
    change ts+(tl+tf) ≤ 3000*X^4
    omega
  · exact (hef 22 (by decide) (by decide) (by decide) (by decide)).trans (by rw [hb22,ha22])
  · exact (hef 2 (by decide) (by decide) (by decide) (by decide)).trans
      ((hbf 2 (by decide) (by decide) (by decide) (by decide)).trans ha2)
  · exact (hef 10 (by decide) (by decide) (by decide) (by decide)).trans hb10

/-- One fixed command runs on the actual raw body and unary header with
a polynomial bound in their physical length, and produces all four
outputs on that same execution. The semantic bridge to Reduction.reduce
is below; the command itself never evaluates that specification. -/
theorem command_polynomial {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) :
    let L := (Encoding.encodeNat n).length+(Encoding.encodeList rawRow F).length
    ∃ t e, t ≤ 3000*(L+1)^4 ∧
      Eval command t (inputState n (Encoding.encodeList rawRow F)) e ∧
      e.stacks 31 = Encoding.encodeList id
        (numberedRows F 0++variableCycles (originalRecords F) 0 n) ∧
      e.stacks 22 = (usedMarks (originalRecords F) 0 n).reverse++[false] ∧
      e.stacks 2 = List.replicate (2*F.flatten.length) true ∧
      e.stacks 10 = Encoding.encodeList id (originalRecords F) := by
  let L := (Encoding.encodeNat n).length+(Encoding.encodeList rawRow F).length
  have hbody := OccurrenceProducer.rawBody_counts_le F
  have hL : n+F.flatten.length+F.length ≤ L := by
    dsimp [L]
    rw [Encoding.length_encodeNat]
    omega
  exact startupLoopFinish_eval F L (by omega) (by omega)

#print axioms command_polynomial

end GIR.Complexity.OccurrenceReductionMachine
