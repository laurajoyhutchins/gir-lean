import GIR.Complexity.Machine.OccurrenceVariableLoop

namespace GIR.Complexity.OccurrenceReductionMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines
open SubexpNormalizeProgram (filterState reverseRecords_eval reverseRecords_budget)
open OccurrenceGroupProducer (groupWords scanCost)
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

/-! Exact input/output composition. All the following estimates refer to
the original fixed command. No host-side reduction or uncharged record
generation is inserted. -/
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

def originalRecords {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) : List (List Bool) :=
  F.flatten.map originalWord

theorem originalRecords_sizes {n B : Nat}
    (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) (hn : n ≤ B) :
    (originalRecords F).length = F.flatten.length ∧
    ∀ w ∈ originalRecords F, w.length ≤ B+1 := by
  refine ⟨by simp [originalRecords],?_⟩
  intro w hw
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
  unfold originalWord
  rw [Encoding.length_encodeNat]
  have := l.variable.isLt
  omega

set_option maxHeartbeats 5000000 in
theorem rowProducer_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (d : Data) (B : Nat) (hn : n ≤ B) (hq : F.flatten.length ≤ B)
    (h0 : d.stacks 0 = []) (h1 : d.stacks 1 = [])
    (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = [])
    (h5 : d.stacks 5 = [false]) (h6 : d.stacks 6 = [false])
    (h7 : d.stacks 7 = Encoding.encodeList rawRow F)
    (h8 : d.stacks 8 = []) (h9 : d.stacks 9 = [false]) :
    ∃ t e, t ≤ 302*(B+1)*(F.flatten.length+F.length)+3 ∧
      Eval rowProducer t d e ∧
      e.stacks = Function.update
        (Function.update (Function.update (Function.update d.stacks 2
          (List.replicate (2*F.flatten.length) true))
          6 (Encoding.encodeList id (originalRecords F).reverse))
          7 []) 9 (Encoding.encodeList id (numberedRows F 0).reverse) := by
  let reg := regs 3 (by decide)
  let a := state10 (d.regs 0) (d.regs 1) (d.regs 2) [] [] [] [] [] [false] [false]
    (Encoding.encodeList rawRow F) [] [false]
  have ha : projectState reg rowPorts d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact h9
  obtain ⟨t,z,ht,h⟩ := OccurrenceProducer.visitFormula_polynomial F 0
    (d.regs 0) (d.regs 1) (d.regs 2) [] [] [] B hn (by omega)
  simp only [List.append_nil,Nat.zero_add,Nat.mul_zero,List.replicate_zero] at h
  let b := state10 false true z [] [] (List.replicate (2*F.flatten.length) true) [] []
    [false] (Encoding.encodeList id (originalRecords F).reverse) [] []
    (Encoding.encodeList id (numberedRows F 0).reverse)
  have tr := compiled_halt_trace h 7 9
  change Trace (compiled OccurrenceProducer.visitFormula 7 9) _
    (a.withPC (some (compiled OccurrenceProducer.visitFormula 7 9).entry)) (b.withPC none) at tr
  rw [← ha] at tr
  let e := embedState reg rowPorts d b
  have he := eval_call_from_state (compiled OccurrenceProducer.visitFormula 7 9)
    reg rowPorts d reg.injective rowPorts.injective tr
  refine ⟨t+1,e,by omega,he,?_⟩
  funext j
  by_cases hin : ∃ k, rowPorts k = j
  · obtain ⟨k,rfl⟩ := hin
    rw [embedState_stack reg rowPorts d b rowPorts.injective]
    fin_cases k <;>
      simp [b,state10,rowPorts,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,Fin.castLEEmb]
  · rw [embedState_stack_frame reg rowPorts d b j hin]
    have h2' : j ≠ 2 := by intro h; subst j; exact hin ⟨2,rfl⟩
    have h6' : j ≠ 6 := by intro h; subst j; exact hin ⟨6,rfl⟩
    have h7' : j ≠ 7 := by intro h; subst j; exact hin ⟨7,rfl⟩
    have h9' : j ≠ 9 := by intro h; subst j; exact hin ⟨9,rfl⟩
    simp [h2',h6',h7',h9']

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
    (by simp [v,pushed,hus])
    (by simp [v,pushed,hus,c,b,a,d,inputState])
    (by simp [v,pushed,hus,c,b,a,d,inputState])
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
    (by simp [a,pushed,h9]) (by simp [a,pushed,h31]) (by simp [a,pushed,h17])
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

#print axioms setup_eval
#print axioms finish_eval


theorem edgeWord_length (a b : List Bool) :
    (edgeWord a b).length = 2*a.length+2*b.length+7 := by
  unfold edgeWord
  rw [Encoding.length_encodeList_cons,Encoding.length_encodeList_cons]
  simp only [id_eq,List.length_cons,Encoding.encodeList,List.length_singleton]
  omega

theorem pathEdges_sizes (a : List Bool) (ws : List (List Bool)) (W : Nat)
    (ha : a.length ≤ W) (hw : ∀ w ∈ ws, w.length ≤ W) :
    (pathEdges a ws).length = ws.length ∧
      ∀ w ∈ pathEdges a ws, w.length ≤ 4*W+7 := by
  induction ws generalizing a with
  | nil => simp [pathEdges]
  | cons b ws ih =>
    have hb := hw b (by simp)
    obtain ⟨hl,hs⟩ := ih b hb (fun w h => hw w (by simp [h]))
    refine ⟨by simp [pathEdges,hl],?_⟩
    intro w h
    simp only [pathEdges,List.mem_cons] at h
    rcases h with rfl | h
    · rw [edgeWord_length]; omega
    · exact hs w h

theorem cycleWords_sizes (ws : List (List Bool)) (W : Nat)
    (hw : ∀ w ∈ ws, w.length ≤ W) :
    (cycleWords ws).length ≤ ws.length ∧
      ∀ w ∈ cycleWords ws, w.length ≤ 4*W+7 := by
  cases ws with
  | nil => simp [cycleWords]
  | cons a ws =>
    cases ws with
    | nil => simp [cycleWords]
    | cons b ws =>
      have ha := hw a (by simp)
      obtain ⟨hl,hs⟩ := pathEdges_sizes a (b::ws) W ha (fun w h => hw w (by simp [h]))
      refine ⟨by simp [cycleWords,hl],?_⟩
      intro w h
      simp only [cycleWords,List.mem_append,List.mem_singleton] at h
      rcases h with h | rfl
      · exact hs w h
      · rw [edgeWord_length]
        have he := hw (pathEnd a (b::ws)) (pathEnd_mem a (b::ws))
        omega

theorem variableCycles_sizes (words : List (List Bool)) (j k B : Nat)
    (hl : words.length ≤ B) :
    (variableCycles words j k).length ≤ k*words.length ∧
      ∀ w ∈ variableCycles words j k, w.length ≤ 8*B+11 := by
  induction k generalizing j with
  | zero => simp [variableCycles]
  | succ k ih =>
    obtain ⟨hg,hw⟩ := groupWords_sizes (Encoding.encodeNat j) words 0 B (by omega)
    obtain ⟨hc,hcword⟩ := cycleWords_sizes _ (2*B+1) hw
    obtain ⟨ht,htword⟩ := ih (j+1)
    refine ⟨?_,?_⟩
    · simp only [variableCycles,List.length_append,Nat.succ_mul]
      omega
    · intro w h
      simp only [variableCycles,List.mem_append] at h
      rcases h with h|h
      · have := hcword w h; omega
      · exact htword w h

/-- A single conservative polynomial bounds the final reversal even
without exploiting disjointness of the groups. The degree-four
estimate is intentionally loose; no optimized constants are needed
for the subexponential theorem. -/
theorem finalReversal_polynomial {n B : Nat}
    (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) (hn : n ≤ B)
    (hsize : F.flatten.length+F.length ≤ B) :
    4+RecordPrograms.budget (fun bits => 5*bits.length+12)
      (numberedRows F 0++variableCycles (originalRecords F) 0 n).reverse
      ≤ 300*(B+1)^4 := by
  let X := B+1
  let rows := numberedRows F 0
  let cycles := variableCycles (originalRecords F) 0 n
  obtain ⟨hr,hrw⟩ := OccurrenceProducer.numberedRows_sizes F 0 (by omega : 0+F.flatten.length ≤ B)
  obtain ⟨ho,how⟩ := originalRecords_sizes F hn
  obtain ⟨hc,hcw⟩ := variableCycles_sizes (originalRecords F) 0 n B (by omega)
  have hlc : cycles.length ≤ B*B := by
    exact hc.trans (Nat.mul_le_mul hn (by omega))
  have hlr : rows.length ≤ B := by dsimp [rows]; omega
  have hl : (rows++cycles).length ≤ X^2 := by
    simp only [List.length_append]
    dsimp [X]
    nlinarith
  have hrow : 1+(4*(B+1)+2)*B ≤ 20*X^2 := by dsimp [X]; nlinarith
  have hcycle : 8*B+11 ≤ 20*X^2 := by dsimp [X]; nlinarith
  have hw : ∀ w ∈ (rows++cycles).reverse, w.length ≤ 20*X^2 := by
    intro w h
    have hm : w ∈ rows++cycles := by simpa using h
    rcases List.mem_append.mp hm with h|h
    · exact (hrw w h).trans hrow
    · exact (hcw w h).trans hcycle
  have hrev := reverseCost_le (rows++cycles).reverse (20*X^2) hw
  rw [List.length_reverse] at hrev
  have hmul := Nat.mul_le_mul_left (11*(20*X^2)+19) hl
  have hpow : 4+(11*(20*X^2)+19)*X^2 ≤ 300*X^4 := by
    have hx : 1 ≤ X := by dsimp [X]; omega
    have hx2 : 1 ≤ X^2 := by exact Nat.one_le_pow _ _ (by omega)
    have hsq : X^2 ≤ X^4 := Nat.pow_le_pow_right (by omega : 0 < X) (by decide)
    have h1 : 1 ≤ X^4 := hx2.trans hsq
    have he : (11*(20*X^2)+19)*X^2 = 220*X^4+19*X^2 := by
      rw [Nat.add_mul, ← Nat.mul_assoc]
      change (220*X^2)*X^2+19*X^2 = _
      rw [Nat.mul_assoc, ← Nat.pow_add]
    rw [he]
    omega
  exact hrev.trans ((Nat.add_le_add_left hmul 4).trans hpow)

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
