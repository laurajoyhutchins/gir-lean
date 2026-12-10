import GIR.Complexity.Representation.BatchRecordModel
import GIR.Complexity.Machine.ContractionBatch
import GIR.Complexity.Machine.IndexedRecordTraversal

/-! A fixed outer record iterator. Each batch carries its runtime axis
and complete polynomial. This consumes a preloaded stream; a generator of
GIR contractions must still be supplied by the geographic algorithm. -/
namespace GIR.Complexity.ContractionStream
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic ProgramEncoding
open ContractionBatch (Batch)
open PolynomialMachine (mass)

abbrev Data := StructuredProgram.State 19 14
abbrev Code := Cmd 19 14

def regs : Fin 16 → Fin 19 := Fin.castAdd 3
def stackMap : Fin 12 → Fin 14 := Fin.castAdd 2
def localState (d : Data) : TermHeaderMachine.Data := ⟨d.regs ∘ regs,d.stacks ∘ stackMap⟩
def totals (d : Data) : SignedTotals := TermContributionMachine.totals (localState d)

def ports : RecordPrograms.Ports 19 14 where
  tag := 16
  present := 17
  found := 18
  source := 12
  payload := 13
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def ready (cap : List Bool) (d : Data) : Prop := ContractionBatch.ready cap (localState d) ∧ d.stacks 0 = []
def bounded (cap : List Bool) (K : Nat) (bs : List Batch) (d : Data) : Prop :=
  ready cap d ∧ mass (totals d)+remaining bs ≤ 2^K

def movePayload : Code := .call (StackRoutines.transferProgram 13 0 0 1)
def callBatch : Code := .call (ProgramLinking.liftProgram ContractionBatch.program regs stackMap)
def callback : Code := .seq movePayload callBatch
def command : Code := RecordPrograms.iterate ports callback
theorem state_local (d : Data) (v pr f : Bool) (src out : List Bool) :
    localState (RecordPrograms.state ports d v pr f src out) = localState d := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i; fin_cases i <;> simp [regs,ports,RecordPrograms.state]
  · funext i; fin_cases i <;> simp [stackMap,ports,RecordPrograms.state]

/-- The two noncallee stacks are the exact additional space of a
lifted batch. The port map is inclusion, not a copying operation. -/
theorem lifted_bits (a : Data) (q : TermHeaderMachine.Data) :
    stackBits (embedState regs stackMap a q).stacks =
      stackBits q.stacks+(a.stacks 12).length+(a.stacks 13).length := by
  have h (i : Fin 12) : (embedState regs stackMap a q).stacks (stackMap i) = q.stacks i :=
    embedState_stack regs stackMap a q (Fin.castAdd_injective 12 2) i
  have h12 := embedState_stack_frame regs stackMap a q 12 (by decide)
  have h13 := embedState_stack_frame regs stackMap a q 13 (by decide)
  unfold stackBits
  rw [Fin.sum_univ_add (a := 12) (b := 2)]
  have hinner : (∑ i : Fin 12, ((embedState regs stackMap a q).stacks (Fin.castAdd 2 i)).length) =
      ∑ i : Fin 12, (q.stacks i).length := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg List.length (h i)
  rw [hinner]
  have houter : (∑ i : Fin 2, ((embedState regs stackMap a q).stacks (Fin.natAdd 12 i)).length) =
      (a.stacks 12).length+(a.stacks 13).length := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((embedState regs stackMap a q).stacks 12).length+
      ((embedState regs stackMap a q).stacks 13).length = _
    rw [h12,h13]
  rw [houter,Nat.add_assoc]

/-- The framed stream retains only the cap and the two canonical
magnitude buckets at a batch boundary. -/
theorem workspace_bits_le (cap : List Bool) (K : Nat) (bs : List Batch)
    (d : Data) (h : bounded cap K bs d) :
    stackBits (IndexedRecordTraversal.workspace ports d).stacks ≤ cap.length+2*(K+1) := by
  have hr := h.1.1
  have h0 := h.1.2
  have h5 : d.stacks 5 = cap := hr.1
  obtain ⟨hp,hn⟩ := (PolynomialMachine.canonical_iff (localState d)).mp hr.2.1
  have hp' : (totals d).positive ≤ 2^K := by
    have hm := h.2
    unfold mass at hm
    omega
  have hn' : (totals d).negative ≤ 2^K := by
    have hm := h.2
    unfold mass at hm
    omega
  have h7 : (d.stacks 7).length ≤ K+1 := by
    change ((localState d).stacks 7).length ≤ K+1
    rw [hp]
    exact binaryNat_length_le hp'
  have h8 : (d.stacks 8).length ≤ K+1 := by
    change ((localState d).stacks 8).length ≤ K+1
    rw [hn]
    exact binaryNat_length_le hn'
  have h1 : d.stacks 1 = [] := hr.2.2 1 (by decide)
  have h2 : d.stacks 2 = [] := hr.2.2 2 (by decide)
  have h3 : d.stacks 3 = [] := hr.2.2 3 (by decide)
  have h4 : d.stacks 4 = [] := hr.2.2 4 (by decide)
  have h6 : d.stacks 6 = [] := hr.2.2 6 (by decide)
  have h9 : d.stacks 9 = [] := hr.2.2 9 (by decide)
  have h10 : d.stacks 10 = [] := hr.2.2 10 (by decide)
  have h11 : d.stacks 11 = [] := hr.2.2 11 (by decide)
  simp [stackBits,Fin.sum_univ_succ,IndexedRecordTraversal.workspace,RecordPrograms.state,
    ports,h0,h1,h2,h3,h4,h5,h6,h9,h10,h11]
  omega

/-- A batch's local allowance depends on its encoding, axis operations
and inner polynomial peak, not on its total execution time. -/
def batchPeakExtra (cap : List Bool) (K : Nat) (b : Batch) : Nat :=
  4*b.payload.length+3+(6*b.axisWord.length+4)+
    PolynomialMachine.peakBudget cap b.axis K b.terms []+(2*(b.axis+1)+3)

def callbackPeakBudget (cap : List Bool) (K : Nat) (b : Batch) (tail : List Bool) : Nat :=
  cap.length+2*(K+1)+2*tail.length+batchPeakExtra cap K b

theorem callback_peak_eval (cap : List Bool) (K : Nat) (b : Batch) (bs : List Batch) (base : Data)
    (hi : bounded cap K (b::bs) base) (tail : List Bool) :
    ∃ t e, t ≤ callbackBudget cap K b ∧ bounded cap K bs e ∧
      (totals e).value = (totals base).value+b.value (toNat cap) ∧
      ProducerControl.PeakEval (callbackPeakBudget cap K b tail)
        callback t (RecordPrograms.state ports base false true false tail b.payload.reverse)
        (RecordPrograms.state ports e false true false tail []) := by
  let d := RecordPrograms.state ports base false true false tail b.payload.reverse
  have hdLocal : localState d = localState base := state_local _ _ _ _ _ _
  have hd0 : d.stacks 0 = [] := by simpa [d,ports,RecordPrograms.state] using hi.1.2
  have hd13 : d.stacks 13 = b.payload.reverse := by simp [d,ports,RecordPrograms.state]
  let a : Data := ⟨readRegs d.regs 0 1 none,StackRoutines.transferStacks 13 0 d.stacks⟩
  have ha : Eval movePayload (3*b.payload.length+3) d a := by
    have h := ListRegisterProgram.transfer_run (r := 19) (s := 14) 13 0 0 1 (by decide) (by decide) d.regs d.stacks
    rw [hd13,List.length_reverse] at h
    exact .call _ h
  have ha0 : (localState a).stacks 0 = b.payload := by simp [localState,stackMap,a,StackRoutines.transferStacks,hd13,hd0,Function.comp_def]
  have haFrame (i : Fin 12) (hi0 : i ≠ 0) : (localState a).stacks i = (localState d).stacks i := by
    fin_cases i <;> simp [localState,stackMap,a,StackRoutines.transferStacks,Function.comp_def] at hi0 ⊢
  have haReady : ContractionBatch.ready cap (localState a) := by
    have h := hi.1.1
    rw [← hdLocal] at h
    refine ⟨(haFrame 5 (by decide)).trans h.1,PolynomialMachine.canonical_frame _ _ (haFrame 7 (by decide)) (haFrame 8 (by decide)) h.2.1,?_⟩
    intro i hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (haFrame _ (by decide)).trans (h.2.2 _ (by decide))
  have haTot : TermContributionMachine.totals (localState a) = totals base := by
    have h7 := haFrame 7 (by decide)
    have h8 := haFrame 8 (by decide)
    rw [hdLocal] at h7 h8
    simp [totals,TermContributionMachine.totals,TermContributionMachine.restrict,TermContributionMachine.stackMap,GeographicAccumulator.totals,Function.comp_def,h7,h8]
  have hm : mass (TermContributionMachine.totals (localState a))+b.mass ≤ 2^K := by
    rw [haTot]
    have h := hi.2
    change mass (totals base)+(b.mass+remaining bs) ≤ 2^K at h
    omega
  obtain ⟨t,c,hpeak,htrace,ht,hc,hc0,hcm,hcv⟩ := ContractionBatch.program_peak_execution cap K b (localState a) haReady ha0 hm
  let e := embedState regs stackMap a c
  have hself : embedState regs stackMap a (localState a) = a := by
    apply embedState_eq_of_ports regs stackMap a a (localState a) (Fin.castAdd_injective 16 3) (Fin.castAdd_injective 12 2) <;> intros <;> rfl
  have he := eval_call_lifted ContractionBatch.program regs stackMap a (Fin.castAdd_injective 16 3) (Fin.castAdd_injective 12 2) htrace
  change Eval callBatch t (embedState regs stackMap a (localState a)) e at he
  rw [hself] at he
  have heLocal : localState e = c := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; exact embedState_register regs stackMap a c (Fin.castAdd_injective 16 3) i
    · funext i; exact embedState_stack regs stackMap a c (Fin.castAdd_injective 12 2) i
  have heReady : ready cap e := by
    refine ⟨by rwa [heLocal],?_⟩
    exact (embedState_stack regs stackMap a c (Fin.castAdd_injective 12 2) 0).trans hc0
  have heTot : totals e = TermContributionMachine.totals c := by unfold totals; rw [heLocal]
  have hout : RecordPrograms.state ports e false true false tail [] = e := by
    apply RecordPrograms.state_eq_self
    · change e.regs 16 = false
      rw [embedState_register_frame regs stackMap a c 16 (by decide)]
      simp [a,readRegs,d,ports,RecordPrograms.state]
    · change e.regs 17 = true
      rw [embedState_register_frame regs stackMap a c 17 (by decide)]
      simp [a,readRegs,d,ports,RecordPrograms.state]
    · change e.regs 18 = false
      rw [embedState_register_frame regs stackMap a c 18 (by decide)]
      simp [a,readRegs,d,ports,RecordPrograms.state]
    · change e.stacks 12 = tail
      rw [embedState_stack_frame regs stackMap a c 12 (by decide)]
      simp [a,StackRoutines.transferStacks,d,ports,RecordPrograms.state]
    · change e.stacks 13 = []
      rw [embedState_stack_frame regs stackMap a c 13 (by decide)]
      simp [a,StackRoutines.transferStacks]
  have htail : a.stacks 12 = tail := by
    simp [a,StackRoutines.transferStacks,d,ports,RecordPrograms.state]
  have hpacket' : a.stacks 13 = [] := by simp [a,StackRoutines.transferStacks]
  have hlift := hpeak.relocate ContractionBatch.program
    (ProgramLinking.liftProgram ContractionBatch.program regs stackMap)
    regs stackMap id none (a.withPC none)
    (Fin.castAdd_injective 16 3) (Fin.castAdd_injective 12 2) (fun _ => rfl)
    (T := ContractionBatch.peakBudget cap K b (localState a)+tail.length)
    (fun q hq => by
      change stackBits (embedState regs stackMap a (StructuredProgram.State.ofCfg q)).stacks ≤ _
      rw [lifted_bits,htail,hpacket']
      simp only [List.length_nil,Nat.add_zero]
      exact Nat.add_le_add_right hq _)
  have hlift' : ProducerControl.SpaceTrace
      (ProgramLinking.liftProgram ContractionBatch.program regs stackMap)
      (ContractionBatch.peakBudget cap K b (localState a)+tail.length) t
      ((embedState regs stackMap a (localState a)).withPC (some ContractionBatch.program.entry))
      (e.withPC none) := by
    simpa [ProgramLinking.embedCfg,ProgramLinking.relocatePc,StructuredProgram.State.withPC,
      ProgramLinking.liftProgram,embedState,e] using hlift
  rw [hself] at hlift'
  have hcall : ProducerControl.PeakEval
      (ContractionBatch.peakBudget cap K b (localState a)+tail.length) callBatch t a e :=
    ProducerControl.PeakEval.call hlift'.trace hlift'
  have hmove := ProducerControl.PeakEval.of_eval ha
    (S := stackBits d.stacks+(3*b.payload.length+3)) (by omega)
  have hw := workspace_bits_le cap K (b::bs) base hi
  have hdSpace := IndexedRecordTraversal.state_space_le ports
    (IndexedRecordTraversal.workspace ports base) false true false tail b.payload.reverse
  rw [IndexedRecordTraversal.state_workspace] at hdSpace
  change stackBits d.stacks ≤ _ at hdSpace
  rw [List.length_reverse] at hdSpace
  have haSpace : stackBits a.stacks ≤ stackBits d.stacks+(3*b.payload.length+3) := by
    exact hmove.end_le 13 0
  have hsum := lifted_bits a (localState a)
  rw [hself] at hsum
  have hlocalSpace : stackBits (localState a).stacks ≤ stackBits d.stacks+(3*b.payload.length+3) := by omega
  have hbudget : max (stackBits d.stacks+(3*b.payload.length+3))
      (ContractionBatch.peakBudget cap K b (localState a)+tail.length) ≤
      callbackPeakBudget cap K b tail := by
    unfold callbackPeakBudget batchPeakExtra ContractionBatch.peakBudget
    apply max_le
    · omega
    · by_cases hle : stackBits (localState a).stacks+(6*b.axisWord.length+4) ≤
          PolynomialMachine.peakBudget cap b.axis K b.terms []+(2*(b.axis+1)+3)
      · rw [max_eq_right hle]
        omega
      · rw [max_eq_left (by omega : PolynomialMachine.peakBudget cap b.axis K b.terms []+(2*(b.axis+1)+3) ≤
          stackBits (localState a).stacks+(6*b.axisWord.length+4))]
        omega
  refine ⟨3*b.payload.length+3+t,e,?_,⟨heReady,?_⟩,?_,?_⟩
  · unfold callbackBudget; omega
  · rw [heTot]
    rw [haTot] at hcm
    have h := hi.2
    change mass (totals base)+(b.mass+remaining bs) ≤ 2^K at h
    omega
  · rw [heTot,hcv,haTot]
  · rw [hout]; exact (hmove.seq_max hcall).mono hbudget

theorem callback_eval (cap : List Bool) (K : Nat) (b : Batch) (bs : List Batch) (base : Data)
    (hi : bounded cap K (b::bs) base) (tail : List Bool) :
    ∃ t e, t ≤ callbackBudget cap K b ∧ bounded cap K bs e ∧
      (totals e).value = (totals base).value+b.value (toNat cap) ∧
      Eval callback t (RecordPrograms.state ports base false true false tail b.payload.reverse)
        (RecordPrograms.state ports e false true false tail []) := by
  obtain ⟨t,e,ht,hb,hv,he⟩ := callback_peak_eval cap K b bs base hi tail
  exact ⟨t,e,ht,hb,hv,he.1⟩

/-- The stream peak charges the largest batch's nested space certificate,
not the total execution time of that batch or of the stream. -/
theorem loop_peak_eval (cap : List Bool) (K : Nat) (bs : List Batch) (base : Data)
    (hi : bounded cap K bs base) (suffix : List Bool) :
    let C := IndexedRecordTraversal.peakVisit Batch.payload (batchPeakExtra cap K) bs
    let S := cap.length+2*(K+1)+2*(Encoding.encodeList id (bs.map Batch.payload)).length+2*suffix.length+C+2
    ∃ t next, t ≤ 1+budget cap K bs ∧ bounded cap K [] next ∧
      (totals next).value = (totals base).value+(bs.map (Batch.value (toNat cap))).sum ∧
      ProducerControl.PeakEval S (RecordPrograms.loop ports callback) t
        (RecordPrograms.afterTag ports base (bs.map Batch.payload) suffix)
        (RecordPrograms.state ports next false true false suffix []) := by
  dsimp only
  let W := cap.length+2*(K+1)
  let L := (Encoding.encodeList id (bs.map Batch.payload)).length
  let C := IndexedRecordTraversal.peakVisit Batch.payload (batchPeakExtra cap K) bs
  let S := W+2*L+2*suffix.length+C
  let update := fun (a : Int) (b : Batch) => a+b.value (toNat cap)
  let observe := fun a : Data => (totals a).value
  have safeBudget : W+L+suffix.length ≤ S+2 := by
    dsimp [S]
    omega
  obtain ⟨t,next,ht,hfinal,hvalue,he⟩ :=
    IndexedRecordTraversal.loop_fold_certified_uniform_run ports callback Batch.payload
      (callbackBudget cap K) (bounded cap K) observe update suffix W (S+2)
      (workspace_bits_le cap K) bs base hi safeBudget (by
        intro b rest a ha hmem hlen
        let tail := Encoding.encodeList id (rest.map Batch.payload) ++ suffix
        obtain ⟨n,middle,hn,hm,hv,hcallback⟩ := callback_peak_eval cap K b rest a ha tail
        have hvisit := IndexedRecordTraversal.visit_le_peakVisit Batch.payload (batchPeakExtra cap K) bs b hmem
        change 6*b.payload.length+batchPeakExtra cap K b+6 ≤ C at hvisit
        change (Encoding.encodeList id ((b::rest).map Batch.payload)).length ≤ L at hlen
        have htail : tail.length ≤ L+suffix.length := by
          simp only [List.map_cons,Encoding.encodeList,List.length_cons,List.length_append,id_eq] at hlen
          dsimp [tail]
          rw [List.length_append]
          omega
        have hw := workspace_bits_le cap K (b::rest) a ha
        change stackBits (IndexedRecordTraversal.workspace ports a).stacks ≤ W at hw
        have hf := IndexedRecordTraversal.afterTag_space_le ports
          (IndexedRecordTraversal.workspace ports a) ((b::rest).map Batch.payload) suffix
        rw [IndexedRecordTraversal.afterTag_workspace] at hf
        have hr : stackBits (RecordPrograms.afterTag ports a ((b::rest).map Batch.payload) suffix).stacks+
            (6*b.payload.length+4) ≤ S := by
          dsimp [S]
          omega
        have hc : callbackPeakBudget cap K b tail ≤ S := by
          unfold callbackPeakBudget
          change W+2*tail.length+batchPeakExtra cap K b ≤ S
          dsimp [S]
          omega
        have hp := IndexedRecordTraversal.body_peak_eval ports callback b.payload
          (rest.map Batch.payload) suffix a middle n S hr (hcallback.mono hc)
        exact ⟨_,middle,by omega,hm,hv,hp⟩)
  have sum_fold : bs.foldl update (observe base) =
      observe base+(bs.map (Batch.value (toNat cap))).sum := by
    dsimp only [update]
    rw [← List.foldl_map,List.sum_eq_foldr,List.foldl_eq_apply_foldr]

  rw [sum_fold] at hvalue
  exact ⟨t,next,ht,hfinal,hvalue,he⟩

theorem loop_eval (cap : List Bool) (K : Nat) (bs : List Batch) (base : Data)
    (hi : bounded cap K bs base) (suffix : List Bool) :
    ∃ t next, t ≤ 1+budget cap K bs ∧ bounded cap K [] next ∧
      (totals next).value = (totals base).value+(bs.map (Batch.value (toNat cap))).sum ∧
      Eval (RecordPrograms.loop ports callback) t
        (RecordPrograms.afterTag ports base (bs.map Batch.payload) suffix)
        (RecordPrograms.state ports next false true false suffix []) := by

  obtain ⟨t,next,ht,hfinal,hvalue,he⟩ := loop_peak_eval cap K bs base hi suffix
  exact ⟨t,next,ht,hfinal,hvalue,he.1⟩


theorem command_eval (cap : List Bool) (K : Nat) (bs : List Batch) (base : Data)
    (hi : bounded cap K bs base) (suffix : List Bool) (v pr f : Bool) :
    ∃ t next, t ≤ 3+budget cap K bs ∧ bounded cap K [] next ∧
      (totals next).value = (totals base).value+(bs.map (Batch.value (toNat cap))).sum ∧
      Eval command t
        (RecordPrograms.state ports base v pr f (encodeRecords (bs.map Batch.payload) ++ suffix) [])
        (RecordPrograms.state ports next false true false suffix []) := by
  obtain ⟨t,next,ht,hb,hval,hloop⟩ := loop_eval cap K bs base hi suffix
  refine ⟨1+(1+t),next,by omega,hb,hval,?_⟩
  exact Eval.seq (RecordPrograms.set_found_eval ports base v pr f false _ [])
    (Eval.seq (RecordPrograms.pop_list_eval ports base (bs.map Batch.payload) suffix v pr) hloop)

def program := compiled command 12 7

theorem program_execution (cap : List Bool) (K : Nat) (bs : List Batch) (base : Data)
    (hi : bounded cap K bs base) (suffix : List Bool) (v pr f : Bool) :
    let start := RecordPrograms.state ports base v pr f (encodeRecords (bs.map Batch.payload) ++ suffix) []
    ∃ t next, t ≤ 4+budget cap K bs ∧ bounded cap K [] next ∧
      (totals next).value = (totals base).value+(bs.map (Batch.value (toNat cap))).sum ∧
      Trace program t (start.withPC (some program.entry)) ((RecordPrograms.state ports next false true false suffix []).withPC none) ∧
      ∀ k c, k ≤ t → Trace program k (start.withPC (some program.entry)) c →
        dataBits c ≤ dataBits (start.withPC (some program.entry : Option (Fin (StructuredCalls.size command+1))))+4+budget cap K bs := by
  dsimp only
  obtain ⟨t,next,ht,hb,hv,he⟩ := command_eval cap K bs base hi suffix v pr f
  obtain ⟨htrace,hspace⟩ := ProducerControl.eval_halt_prefix_space he ht 12 7
  refine ⟨t+1,next,by omega,hb,hv,htrace,?_⟩
  intro k c hk hc
  have hs := hspace k c hk hc
  change dataBits c ≤ stackBits ((RecordPrograms.state ports base v pr f
    (encodeRecords (bs.map Batch.payload) ++ suffix) []).stacks) + (3+budget cap K bs)+1 at hs
  change dataBits c ≤ stackBits ((RecordPrograms.state ports base v pr f
    (encodeRecords (bs.map Batch.payload) ++ suffix) []).stacks) + 4+budget cap K bs
  omega

#print axioms state_local
#print axioms callback_eval
#print axioms loop_eval
#print axioms command_eval
#print axioms program_execution
end GIR.Complexity.ContractionStream
