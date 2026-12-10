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
set_option maxHeartbeats 2000000 in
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
  let bits := pre.length*(w+1)+(w+1)
  let total := t+(5*bits+7+(u+(3*bits+7)))
  have htotal : Eval command total (start regs w (pre++z::post) v idx)
      (result rf w (pre++(z+v)::post) rest) := by
    simpa only [start,result,htab,htab',inc,total,bits] using h
  refine ⟨total,rf,rest,htotal,hz,hr,?_⟩
  unfold updateAllowance total bits
  rw [show (pre.length+1)*(w+1) = pre.length*(w+1)+(w+1) by simp [Nat.add_mul]]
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

open GIR.Algebra.OwnershipQuotient

/-- The actual physical insertion callback, stated against the existing
dense scatter operation on arrays. The dropped-target case is handled
by the producer's branch and makes no call to this command. -/
theorem scatter_execution (regs : Fin 11 → Bool) (w : Nat) (xs : Array Int)
    (i : Nat) (z : Int) (idx : List Bool) (hi : i < xs.size)
    (hidx : CounterPrograms.value idx = i)
    (hfit : arrayMass xs+z.natAbs < 2^w) :
    ∃ t rf rest, Trace program t
      ((start regs w xs.toList z idx).withPC (some program.entry))
      ((result rf w (scatterStep xs (some i) z).toList rest).withPC none) ∧
      CounterPrograms.value rest = 0 ∧ rest.length = idx.length ∧
      t ≤ updateAllowance i w idx.length+1 := by
  let pre := xs.toList.take i
  let post := xs.toList.drop (i+1)
  have hl : i < xs.toList.length := by simpa using hi
  let old := xs.toList[i]
  have hp : pre.length = i := by
    simp [pre,Nat.min_eq_left (by omega : i ≤ xs.size)]
  have he : pre++old::post = xs.toList := by
    rw [show old::post = xs.toList.drop i from List.getElem_cons_drop hl]
    exact List.take_append_drop _ _
  have hv : old = arrayRead xs i := by
    unfold old
    rw [Array.getElem_toList]
    simp [arrayRead,Array.getElem?_eq_getElem hi]
  have ha := arrayMass_cell_le xs i hi
  have hreserve : old.natAbs+z.natAbs < 2^w := by rw [hv]; omega
  obtain ⟨t,rf,rest,ht,hz,hL,hcost⟩ :=
    program_execution regs w pre post old z idx (hidx.trans hp.symm) hreserve
  have henc : encodeTable w (pre++(old+z)::post) =
      encodeTable w (scatterStep xs (some i) z).toList := by
    calc
      _ = replaceBits w pre.length (encodeTable w (pre++old::post))
          (encodeCell w (old+z)) := (replaceBits_at w pre post old (old+z)).symm
      _ = _ := by rw [hp,he,hv,scatter_write w i xs z hi]
  have hresult : result rf w (pre++(old+z)::post) rest =
      result rf w (scatterStep xs (some i) z).toList rest := by
    simp only [result,henc]
  rw [he,hresult] at ht
  rw [hp] at hcost
  exact ⟨t,rf,rest,ht,hz,hL,hcost⟩

/-- Uniform polynomial charge in the already bounded producer dimension.
This includes the final compiled halt, not a unit-cost indexing assumption. -/
theorem updateAllowance_le (i w L M : Nat) (hi : i < M+1)
    (hw : w ≤ M+1) (hL : L ≤ M+1) :
    updateAllowance i w L+1 ≤ 200*(M+2)^2 := by
  let Q := M+2
  have hQ : 0 < Q := by omega
  have h1 : i ≤ Q := by omega
  have h2 : i+1 ≤ Q := by omega
  have h3 : w+1 ≤ Q := by omega
  have h4 : L+1 ≤ Q := by omega
  have h5 : i*(7*(w+1)+5) ≤ Q*(12*Q) :=
    Nat.mul_le_mul h1 (by omega)
  have h6 : (i+1)*(16*L+16) ≤ Q*(16*Q) :=
    Nat.mul_le_mul h2 (by omega)
  have h7 : (i+1)*(w+1) ≤ Q*Q := Nat.mul_le_mul h2 h3
  have h8 : Q ≤ Q*Q := Nat.le_mul_of_pos_left Q hQ
  have he5 : Q*(12*Q) = 12*(Q*Q) := by ac_rfl
  have he6 : Q*(16*Q) = 16*(Q*Q) := by ac_rfl
  rw [he5] at h5
  rw [he6] at h6
  change updateAllowance i w L+1 ≤ 200*Q^2
  unfold updateAllowance offsetAllowance
  rw [Nat.pow_two]
  omega

/-- Apply the existing compiled update to an admitted convolution pair.
Target computation and coefficient multiplication must still be lowered
by the producer; this theorem charges only the concrete update service.
A discarded destination is a semantic no-op, not an execution claim. -/
theorem pair_update_execution (regs : Fin 11 → Bool) (w c a : Nat)
    (right : Array Int) (i : Nat) (v : Int) (j : Nat) (acc : Array Int)
    (k : Nat) (idx : List Bool) (hd : acc.size = cells c a)
    (hk : cellProduct c a i j = some k)
    (hidx : CounterPrograms.value idx = k)
    (hreserve : arrayMass acc + v.natAbs *
      natSum (j+1) (fun l => (arrayRead right l).natAbs) < 2^w) :
    ∃ t rf rest, Trace program t
      ((start regs w acc.toList (v * arrayRead right j) idx).withPC (some program.entry))
      ((result rf w (pairScatter c a right i v j acc).toList rest).withPC none) ∧
      CounterPrograms.value rest = 0 ∧ rest.length = idx.length ∧
      t ≤ updateAllowance k w idx.length+1 ∧
      (pairScatter c a right i v j acc).size = cells c a ∧
      arrayMass (pairScatter c a right i v j acc) +
        v.natAbs * natSum j (fun l => (arrayRead right l).natAbs) < 2^w := by
  obtain ⟨hrange,hfit,hsize,hnext⟩ :=
    pairScatter_service_admitted c a right i v j w acc hd hreserve
  obtain ⟨t,rf,rest,ht,hzero,hlen,hcost⟩ :=
    scatter_execution regs w acc k (v * arrayRead right j) idx (hrange k hk) hidx hfit
  have hpair : pairScatter c a right i v j acc =
      scatterStep acc (some k) (v * arrayRead right j) := by
    simp only [pairScatter,hk]
  rw [← hpair] at ht
  exact ⟨t,rf,rest,ht,hzero,hlen,hcost,hsize,hnext⟩

#print axioms pair_update_execution

#print axioms scatter_execution
#print axioms updateAllowance_le
#print axioms prepareOffset_eval
#print axioms openCell_eval_link
#print axioms addCell_eval_link
#print axioms closeCell_eval_link
#print axioms command_eval
#print axioms program_execution
end GIR.Complexity.FixedCoefficientUpdate
