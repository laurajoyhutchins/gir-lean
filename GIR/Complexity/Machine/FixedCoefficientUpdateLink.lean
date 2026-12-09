import GIR.Complexity.Machine.FixedCoefficientUpdateProof

/-! End-to-end measured single-cell update. The arithmetic service is the
actual fixed signedAdd program, not an existential caller callback.
The binary index, unary cell width and incoming coefficient are input
ports. Computing the mixed-radix target and contribution in the producer,
and prefix-space qualification, are separate obligations. -/
namespace GIR.Complexity.FixedCoefficientUpdate
open OAI.Algorithms.SubexponentialSAT
open StructuredCalls BitProgram
open GIR.Complexity.FixedCoefficientTape

def updateData (regs : Fin 11 → Bool)
    (tape offset pre width cell incoming idx : List Bool) : Data :=
  ⟨regs, ![tape,offset,pre,width,cell,incoming,[],[],[],[],idx,[],[]]⟩

def start (regs : Fin 11 → Bool) (w : Nat) (xs : List Int) (v : Int)
    (idx : List Bool) : Data :=
  updateData regs (encodeTable w xs) [] [] (List.replicate (w+1) true)
    [] (encodeCell w v) idx

def result (regs : Fin 11 → Bool) (w : Nat) (xs : List Int) (idx : List Bool) : Data :=
  updateData regs (encodeTable w xs) [] [] [] [] [] idx

def offsetAllowance (i w L : Nat) : Nat :=
  i*(7*(w+1)+5)+(i+1)*(16*L+16)

def updateAllowance (i w L : Nat) : Nat :=
  offsetAllowance i w L + 8*((i+1)*(w+1)) + 60*w+73

private theorem offsetRegs_inj : Function.Injective offsetRegs :=
  Fin.castAdd_injective 5 6
private theorem accessRegs_inj : Function.Injective accessRegs :=
  Fin.castAdd_injective 2 9

/-- Exact stack vector after the offset loop. The binary counter has
been consumed to zero, but its original bit width is preserved. -/
theorem prepareOffset_eval (regs : Fin 11 → Bool) (w i : Nat)
    (tape incoming idx : List Bool) (hi : CounterPrograms.value idx = i) :
    ∃ t rf rest,
      Eval prepareOffset t
        (updateData regs tape [] [] (List.replicate (w+1) true) [] incoming idx)
        (updateData rf tape (List.replicate (i*(w+1)) true) []
          (List.replicate (w+1) true) [] incoming rest) ∧
      CounterPrograms.value rest = 0 ∧ rest.length = idx.length ∧
      t ≤ offsetAllowance i w idx.length+1 := by
  let d := updateData regs tape [] [] (List.replicate (w+1) true) [] incoming idx
  let a := projectState offsetRegs offsetPorts d
  have hv : CounterPrograms.value (a.stacks FixedCoefficientOffset.ports.counter) = i := hi
  obtain ⟨t,b,hb,hinv,hz,hl,hs,ht⟩ :=
    FixedCoefficientOffset.command_eval (w+1) a (by rfl) (by
      simp [FixedCoefficientOffset.invariant,a,projectState,offsetPorts,d,updateData])
  rw [hv] at hinv ht
  have hL : (a.stacks FixedCoefficientOffset.ports.counter).length = idx.length := rfl
  rw [hL] at hl ht
  let e := embedState offsetRegs offsetPorts d b
  have he := eval_liftCommand_from_state FixedCoefficientOffset.command 0 3
    offsetRegs offsetPorts d offsetRegs_inj offsetPorts_inj hb
  have hshape : e = updateData e.regs tape (List.replicate (i*(w+1)) true) []
      (List.replicate (w+1) true) [] incoming (b.stacks 0) := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext j
    fin_cases j
    · exact embedState_stack_frame offsetRegs offsetPorts d b 0 (by decide)
    · exact (embedState_stack offsetRegs offsetPorts d b offsetPorts_inj 3).trans hinv.2.1
    · exact embedState_stack_frame offsetRegs offsetPorts d b 2 (by decide)
    · exact (embedState_stack offsetRegs offsetPorts d b offsetPorts_inj 2).trans hinv.1
    · exact embedState_stack_frame offsetRegs offsetPorts d b 4 (by decide)
    · exact embedState_stack_frame offsetRegs offsetPorts d b 5 (by decide)
    · exact embedState_stack_frame offsetRegs offsetPorts d b 6 (by decide)
    · exact embedState_stack_frame offsetRegs offsetPorts d b 7 (by decide)
    · exact embedState_stack_frame offsetRegs offsetPorts d b 8 (by decide)
    · exact embedState_stack_frame offsetRegs offsetPorts d b 9 (by decide)
    · exact embedState_stack offsetRegs offsetPorts d b offsetPorts_inj 0
    · exact (embedState_stack offsetRegs offsetPorts d b offsetPorts_inj 1).trans hs
    · exact (embedState_stack offsetRegs offsetPorts d b offsetPorts_inj 4).trans hinv.2.2
  change Eval prepareOffset (t+1) d e at he
  rw [hshape] at he
  exact ⟨t+1,e.regs,b.stacks 0,he,hz,hl,by unfold offsetAllowance; omega⟩

/-- The local open/close routine sees exactly its five assigned stacks,
while the contribution and binary counter are preserved by framing. -/
theorem openCell_eval_link (regs : Fin 11 → Bool) (pre word tail incoming idx : List Bool) :
    ∃ rf, Eval openCell (5*(pre.length+word.length)+7)
      (updateData regs (pre++word++tail) (List.replicate pre.length true) []
        (List.replicate word.length true) [] incoming idx)
      (updateData rf tail [] pre.reverse [] word.reverse incoming idx) := by
  let d := updateData regs (pre++word++tail) (List.replicate pre.length true) []
    (List.replicate word.length true) [] incoming idx
  let b := FixedCoefficientAccess.opened FixedCoefficientAccess.zeroRegs pre tail word
  have hp : projectState accessRegs accessPorts d =
      FixedCoefficientAccess.closed (d.regs ∘ accessRegs) (pre++word++tail)
        pre.length word.length := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext j
    fin_cases j <;> rfl
  have hb := FixedCoefficientAccess.openCell_eval (d.regs ∘ accessRegs) pre word tail
  rw [← hp] at hb
  let e := embedState accessRegs accessPorts d b
  have he := eval_liftCommand_from_state FixedCoefficientAccess.openCell 0 4
    accessRegs accessPorts d accessRegs_inj accessPorts_inj hb
  have hs : e = updateData e.regs tail [] pre.reverse [] word.reverse incoming idx := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext j
    fin_cases j
    · exact embedState_stack accessRegs accessPorts d b accessPorts_inj 0
    · exact embedState_stack accessRegs accessPorts d b accessPorts_inj 1
    · exact embedState_stack accessRegs accessPorts d b accessPorts_inj 2
    · exact embedState_stack accessRegs accessPorts d b accessPorts_inj 3
    · exact embedState_stack accessRegs accessPorts d b accessPorts_inj 4
    all_goals exact embedState_stack_frame accessRegs accessPorts d b _ (by decide)
  change Eval openCell _ d e at he
  rw [hs] at he
  exact ⟨e.regs,by simpa only [Nat.add_assoc] using he⟩

theorem addCell_eval_link (regs : Fin 11 → Bool) (pre tail idx : List Bool)
    (w : Nat) (z v : Int) (hfit : z.natAbs+v.natAbs < 2^w) :
    ∃ t rf, Eval addCell t
      (updateData regs tail [] pre.reverse [] (encodeCell w z).reverse (encodeCell w v) idx)
      (updateData rf tail [] pre.reverse [] (encodeCell w (z+v)).reverse [] idx) ∧
      t ≤ 60*w+58 := by
  let d := updateData regs tail [] pre.reverse [] (encodeCell w z).reverse (encodeCell w v) idx
  obtain ⟨t,rf,hb,ht⟩ := signedAdd_encoded_eval regs w z v hfit
  let b := arithmeticResult rf (encodeCell w (z+v)).reverse
  have hp : projectState id arithmeticPorts d =
      arithmeticInput regs (encodeCell w z) (encodeCell w v) := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext j
    fin_cases j <;> rfl
  have htrace := compiled_halt_trace hb 0 0
  rw [← hp] at htrace
  let e := embedState id arithmeticPorts d b
  have he := eval_call_from_state signedAddProgram id arithmeticPorts d
    Function.injective_id arithmeticPorts_inj htrace
  have hs : e = updateData e.regs tail [] pre.reverse [] (encodeCell w (z+v)).reverse [] idx := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext j
    fin_cases j
    · exact embedState_stack_frame id arithmeticPorts d b 0 (by decide)
    · exact embedState_stack_frame id arithmeticPorts d b 1 (by decide)
    · exact embedState_stack_frame id arithmeticPorts d b 2 (by decide)
    · exact embedState_stack_frame id arithmeticPorts d b 3 (by decide)
    · exact embedState_stack id arithmeticPorts d b arithmeticPorts_inj 0
    · exact embedState_stack id arithmeticPorts d b arithmeticPorts_inj 1
    · exact embedState_stack id arithmeticPorts d b arithmeticPorts_inj 2
    · exact embedState_stack id arithmeticPorts d b arithmeticPorts_inj 3
    · exact embedState_stack id arithmeticPorts d b arithmeticPorts_inj 4
    · exact embedState_stack id arithmeticPorts d b arithmeticPorts_inj 5
    all_goals exact embedState_stack_frame id arithmeticPorts d b _ (by decide)
  change Eval addCell (t+1) d e at he
  rw [hs] at he
  exact ⟨t+1,e.regs,he,by omega⟩

theorem closeCell_eval_link (regs : Fin 11 → Bool) (pre word tail idx : List Bool) :
    ∃ rf, Eval closeCell (3*(pre.length+word.length)+7)
      (updateData regs tail [] pre.reverse [] word.reverse [] idx)
      (updateData rf (pre++word++tail) [] [] [] [] [] idx) := by
  let d := updateData regs tail [] pre.reverse [] word.reverse [] idx
  let b := FixedCoefficientAccess.closed FixedCoefficientAccess.zeroRegs (pre++word++tail) 0 0
  have hp : projectState accessRegs accessPorts d =
      FixedCoefficientAccess.opened (d.regs ∘ accessRegs) pre tail word := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext j
    fin_cases j <;> rfl
  have hb := FixedCoefficientAccess.closeCell_eval (d.regs ∘ accessRegs) pre tail word
  rw [← hp] at hb
  let e := embedState accessRegs accessPorts d b
  have he := eval_liftCommand_from_state FixedCoefficientAccess.closeCell 4 0
    accessRegs accessPorts d accessRegs_inj accessPorts_inj hb
  have hs : e = updateData e.regs (pre++word++tail) [] [] [] [] [] idx := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext j
    fin_cases j
    · exact embedState_stack accessRegs accessPorts d b accessPorts_inj 0
    · exact embedState_stack accessRegs accessPorts d b accessPorts_inj 1
    · exact embedState_stack accessRegs accessPorts d b accessPorts_inj 2
    · exact embedState_stack accessRegs accessPorts d b accessPorts_inj 3
    · exact embedState_stack accessRegs accessPorts d b accessPorts_inj 4
    all_goals exact embedState_stack_frame accessRegs accessPorts d b _ (by decide)
  change Eval closeCell _ d e at he
  rw [hs] at he
  exact ⟨e.regs,by simpa only [Nat.add_assoc] using he⟩

/-- The concrete linked update consumes the input contribution and
returns the exact table with the selected coefficient increased by it.
No premise assumes a successful run of the arithmetic callback. -/
theorem command_eval (regs : Fin 11 → Bool) (w : Nat) (pre post : List Int)
    (z v : Int) (idx : List Bool)
    (hi : CounterPrograms.value idx = pre.length)
    (hfit : z.natAbs+v.natAbs < 2^w) :
    ∃ t rf rest, Eval command t
      (start regs w (pre++z::post) v idx)
      (result rf w (pre++(z+v)::post) rest) ∧
      CounterPrograms.value rest = 0 ∧ rest.length = idx.length ∧
      t ≤ updateAllowance pre.length w idx.length := by
  let p := encodeTable w pre
  let q := encodeTable w post
  let old := encodeCell w z
  let new := encodeCell w (z+v)
  let inc := encodeCell w v
  have hl : p.length = pre.length*(w+1) := encodeTable_length w pre
  have ho : old.length = w+1 := encodeCell_length w z
  have hn : new.length = w+1 := encodeCell_length w (z+v)
  have htab : encodeTable w (pre++z::post) = p++old++q := by
    simp [p,q,old,encodeTable,List.flatMap_append,List.append_assoc]
  have htab' : encodeTable w (pre++(z+v)::post) = p++new++q := by
    simp [p,q,new,encodeTable,List.flatMap_append,List.append_assoc]
  obtain ⟨t,r,rest,hp,hz,hr,ht⟩ :=
    prepareOffset_eval regs w pre.length (p++old++q) inc idx hi
  obtain ⟨s,hs⟩ := openCell_eval_link r p old q inc rest
  rw [hl,ho] at hs
  obtain ⟨u,s',ha,hu⟩ := addCell_eval_link s p q rest w z v hfit
  obtain ⟨rf,hc⟩ := closeCell_eval_link s' p new q rest
  rw [hl,hn] at hc
  have h := Eval.seq hp (Eval.seq hs (Eval.seq ha hc))
  refine ⟨_,rf,rest,?_,hz,hr,?_⟩
  · simpa only [start,result,htab,htab',inc] using h
  · unfold updateAllowance
    omega

/-- Compiled trace of the actual fixed linked program. -/
theorem program_execution (regs : Fin 11 → Bool) (w : Nat) (pre post : List Int)
    (z v : Int) (idx : List Bool)
    (hi : CounterPrograms.value idx = pre.length)
    (hfit : z.natAbs+v.natAbs < 2^w) :
    ∃ t rf rest, Trace program t
      ((start regs w (pre++z::post) v idx).withPC (some program.entry))
      ((result rf w (pre++(z+v)::post) rest).withPC none) ∧
      CounterPrograms.value rest = 0 ∧ rest.length = idx.length ∧
      t ≤ updateAllowance pre.length w idx.length+1 := by
  obtain ⟨t,rf,rest,h,hz,hl,ht⟩ := command_eval regs w pre post z v idx hi hfit
  exact ⟨t+1,rf,rest,compiled_halt_trace h 0 0,hz,hl,by omega⟩

#print axioms prepareOffset_eval
#print axioms openCell_eval_link
#print axioms addCell_eval_link
#print axioms closeCell_eval_link
#print axioms command_eval
#print axioms program_execution
end GIR.Complexity.FixedCoefficientUpdate
