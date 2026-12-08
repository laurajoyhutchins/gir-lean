import GIR.Complexity.ContractionBatch

/-! A fixed outer record iterator. Each batch carries its runtime axis
and complete polynomial. This consumes a preloaded stream; a generator of
GIR contractions must still be supplied by the geographic algorithm. -/
namespace GIR.Complexity.ContractionStream
open OAI.Algorithms.SubexponentialSAT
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
def remaining (bs : List Batch) : Nat := (bs.map Batch.mass).sum
def bounded (cap : List Bool) (K : Nat) (bs : List Batch) (d : Data) : Prop :=
  ready cap d ∧ mass (totals d)+remaining bs ≤ 2^K

def movePayload : Code := .call (StackRoutines.transferProgram 13 0 0 1)
def callBatch : Code := .call (ProgramLinking.liftProgram ContractionBatch.program regs stackMap)
def callback : Code := .seq movePayload callBatch
def command : Code := RecordPrograms.iterate ports callback
def callbackBudget (cap : List Bool) (K : Nat) (b : Batch) : Nat :=
  3*b.payload.length+4+ContractionBatch.budget cap K b
def budget (cap : List Bool) (K : Nat) (bs : List Batch) : Nat :=
  (bs.map fun b => 6*b.payload.length+callbackBudget cap K b+7).sum

theorem state_local (d : Data) (v pr f : Bool) (src out : List Bool) :
    localState (RecordPrograms.state ports d v pr f src out) = localState d := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i; fin_cases i <;> simp [regs,ports,RecordPrograms.state]
  · funext i; fin_cases i <;> simp [stackMap,ports,RecordPrograms.state]

theorem callback_eval (cap : List Bool) (K : Nat) (b : Batch) (bs : List Batch) (base : Data)
    (hi : bounded cap K (b::bs) base) (tail : List Bool) :
    ∃ t e, t ≤ callbackBudget cap K b ∧ bounded cap K bs e ∧
      (totals e).value = (totals base).value+b.value (toNat cap) ∧
      Eval callback t (RecordPrograms.state ports base false true false tail b.payload.reverse)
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
  obtain ⟨t,c,htrace,ht,hc,hc0,hcm,hcv⟩ := ContractionBatch.program_execution cap K b (localState a) haReady ha0 hm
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
  refine ⟨3*b.payload.length+3+t,e,?_,⟨heReady,?_⟩,?_,?_⟩
  · unfold callbackBudget; omega
  · rw [heTot]
    rw [haTot] at hcm
    have h := hi.2
    change mass (totals base)+(b.mass+remaining bs) ≤ 2^K at h
    omega
  · rw [heTot,hcv,haTot]
  · rw [hout]; exact ha.seq he

theorem loop_eval (cap : List Bool) (K : Nat) (bs : List Batch) (base : Data)
    (hi : bounded cap K bs base) (suffix : List Bool) :
    ∃ t next, t ≤ 1+budget cap K bs ∧ bounded cap K [] next ∧
      (totals next).value = (totals base).value+(bs.map (Batch.value (toNat cap))).sum ∧
      Eval (RecordPrograms.loop ports callback) t
        (RecordPrograms.afterTag ports base (bs.map Batch.payload) suffix)
        (RecordPrograms.state ports next false true false suffix []) := by
  induction bs generalizing base with
  | nil =>
    refine ⟨1,base,by simp [budget],hi,by simp,?_⟩
    apply Eval.while_false
    simp [RecordPrograms.afterTag]
  | cons b bs ih =>
    let rest := bs.map Batch.payload
    let tail := Encoding.encodeList id rest ++ suffix
    obtain ⟨n,middle,hn,hm,hv,hcb⟩ := callback_eval cap K b bs base hi tail
    have hreader : Eval (RecordPrograms.reader ports) (6*b.payload.length+4)
        (RecordPrograms.afterTag ports base (b.payload::rest) suffix)
        (RecordPrograms.state ports base false true false tail b.payload.reverse) := by
      simpa [RecordPrograms.afterTag,tail] using RecordPrograms.reader_eval ports base b.payload tail [] true true false
    have hguard : (RecordPrograms.afterTag ports base (b.payload::rest) suffix).regs ports.tag = true := by simp [RecordPrograms.afterTag]
    have hbranch : Eval (.ite ports.found (RecordPrograms.atom (.set ports.tag false))
        (RecordPrograms.atom (.pop ports.source ports.tag ports.present))) 2
        (RecordPrograms.state ports middle false true false tail [])
        (RecordPrograms.afterTag ports middle rest suffix) := by
      apply Eval.ite_false (by simp)
      exact RecordPrograms.pop_list_eval ports middle rest suffix false true
    obtain ⟨m,next,ht,htb,hfold,hrest⟩ := ih middle hm
    have hrun := Eval.while_true hguard (hreader.seq (hcb.seq hbranch)) hrest
    refine ⟨_,next,?_,htb,?_,hrun⟩
    · simp only [budget,List.map_cons,List.sum_cons] at *; omega
    · rw [hfold,hv,List.map_cons,List.sum_cons]; omega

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
  refine ⟨t+1,next,by omega,hb,hv,compiled_halt_trace he 12 7,?_⟩
  intro k c hk htrace
  have h := trace_dataBits program htrace
  omega

#print axioms state_local
#print axioms callback_eval
#print axioms loop_eval
#print axioms command_eval
#print axioms program_execution
end GIR.Complexity.ContractionStream
