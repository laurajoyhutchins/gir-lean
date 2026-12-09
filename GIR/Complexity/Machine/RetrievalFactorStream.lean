import GIR.Complexity.Machine.RetrievalFactorPacket
import GIR.Complexity.Machine.ArchiveTransfer
import GIR.Complexity.Machine.ProducerFrameMachine
import GIR.Complexity.Machine.ProducerWorkspaceReset

/-! Physical streaming of prepared retrieval factor packets. The packet
machine has private work ports; the outer iterator's unread input and
reverse output collector are never exposed to it. The existing record
writer and reset are reused. The list induction belongs to the existing
IndexedRecordTraversal theorem, not to this module. -/
namespace GIR.Complexity.RetrievalFactorStream
open GIR.Algebra GIR.Geography GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open RetrievalFactorProducer (packetCommand)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

abbrev Data := StructuredProgram.State 148 126
abbrev Code := Cmd 148 126

def factorRegs : Fin 142 → Fin 148 := Fin.castAdd 6
def factorStacks : Fin 123 → Fin 126 := Fin.castAdd 3
def writerRegs : Fin 3 → Fin 148 := ![142,143,144]
def writerStacks : Fin 4 → Fin 126 := ![123,81,125,124]

theorem factorRegs_inj : Function.Injective factorRegs := Fin.castAdd_injective 142 6
theorem factorStacks_inj : Function.Injective factorStacks := Fin.castAdd_injective 123 3
theorem writerRegs_inj : Function.Injective writerRegs := by decide
theorem writerStacks_inj : Function.Injective writerStacks := by decide

def outer : RecordPrograms.Ports 148 126 where
  source := 123
  payload := 124
  tag := 145
  present := 146
  found := 147
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def privatePorts : List (Fin 126) := (List.finRange 123).map factorStacks

theorem privatePorts_mem (i : Fin 126) : i ∈ privatePorts ↔ i.val < 123 := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact j.isLt
  · intro h
    exact List.mem_map.mpr ⟨⟨i.val,h⟩,by simp,Fin.ext rfl⟩

def clean (a : Data) : Prop := ∀ i : Fin 123, a.stacks (factorStacks i) = []
def load : Code := .call (StackRoutines.transferProgram 124 81 142 143)
def runFactorWith (kernel : RetrievalFactorProducer.Code) : Code :=
  liftCommand kernel 81 0 factorRegs factorStacks
abbrev runFactor : Code := runFactorWith packetCommand
def takeOutput : Code := .call (StackRoutines.transferProgram 0 124 142 143)
def emit : Code := liftCommand ProducerFrameMachine.recordCons 3 2 writerRegs writerStacks
def reset : Code := ProducerFieldLoader.clearMany 142 143 privatePorts
def produceOneWith (kernel : RetrievalFactorProducer.Code) : Code :=
  .seq load (.seq (runFactorWith kernel) (.seq takeOutput reset))
abbrev produceOne : Code := produceOneWith packetCommand
def callback : Code := .seq produceOne emit
def command : Code := RecordPrograms.iterate outer callback

/-- Both transfer calls use the same exact stack and register frame.
No second input-specific or output-specific transfer proof is needed. -/
private theorem output_transfer_eval (a : Data) (bits : List Bool)
    (h0 : a.stacks 0 = bits) (h124 : a.stacks 124 = []) :
    ∃ b, Eval takeOutput (3*bits.length+3) a b ∧
      b.stacks 0 = [] ∧ b.stacks 124 = bits.reverse ∧
      (∀ i, i ≠ 0 → i ≠ 124 → b.stacks i = a.stacks i) ∧
      (∀ j, j ≠ 142 → j ≠ 143 → b.regs j = a.regs j) := by
  obtain ⟨b,he,hs,hd,hf,hr⟩ :=
    ArchiveTransfer.reverse_eval 0 124 142 143 (by decide) (by decide) a bits.reverse (by simpa using h0) h124
  exact ⟨b,by simpa [takeOutput] using he,hs,hd,hf,hr⟩

/-- Exact writer invocation on the reserved outer ports. -/
private theorem emit_eval (a : Data) (bits out : List Bool)
    (hp : a.stacks 124 = bits.reverse) (ho : a.stacks 125 = out) :
    ∃ b, Eval emit (5*bits.length+8) a b ∧
      b.stacks 125 = true::(Encoding.frame bits++out) ∧
      b.stacks 124 = [] ∧ b.stacks 123 = a.stacks 123 ∧
      (∀ j, 145 ≤ j.val → b.regs j = a.regs j) ∧
      (∀ i : Fin 123, b.stacks (factorStacks i) = a.stacks (factorStacks i)) := by
  let v := a.regs 142
  let pr := a.regs 143
  let f := a.regs 144
  let src := a.stacks 123
  let w := a.stacks 81
  have hstart : projectState writerRegs writerStacks a =
      SubexpNormalizeProgram.filterState v pr f src w out bits.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> first | rfl | exact ho | exact hp
  let z := SubexpNormalizeProgram.filterState true false f src w
    (true::(Encoding.frame bits++out)) []
  have he := ProducerFrameMachine.recordCons_eval bits src w out v pr f
  rw [← hstart] at he
  let b := embedState writerRegs writerStacks a z
  have hrun := eval_liftCommand_from_state ProducerFrameMachine.recordCons 3 2
    writerRegs writerStacks a writerRegs_inj writerStacks_inj he
  refine ⟨b,?_,?_,?_,?_,?_,?_⟩
  · change Eval emit (5*bits.length+8) a b
    exact hrun
  · exact embedState_stack writerRegs writerStacks a z writerStacks_inj 2
  · exact embedState_stack writerRegs writerStacks a z writerStacks_inj 3
  · exact embedState_stack writerRegs writerStacks a z writerStacks_inj 0
  · intro j hj
    apply embedState_register_frame writerRegs writerStacks a z j
    rintro ⟨i,hi⟩
    have h : (writerRegs i).val < 145 := by fin_cases i <;> decide
    rw [hi] at h
    omega
  · intro i
    by_cases hi : i = 81
    · subst i
      exact embedState_stack writerRegs writerStacks a z writerStacks_inj 1
    · apply embedState_stack_frame writerRegs writerStacks a z (factorStacks i)
      rintro ⟨j,hj⟩
      have hv := congrArg (fun j : Fin 126 => j.val) hj
      have hil := i.isLt
      fin_cases j <;> simp [writerStacks,factorStacks] at hv <;> try omega
      exact hi (Fin.ext hv.symm)

/-- The local exact execution theorem suffices to qualify a stream
callback. Cleanup charges actual finite-bit growth, never the size of the
unread source or the accumulated output stream. -/
def produceAllowance (input output : List Bool) (T : Nat) : Nat :=
  3*input.length+3+(T+1)+(3*output.length+3)+
    123*(2*(input.length+T+1)+3)

def visitAllowance (input output : List Bool) (T : Nat) : Nat :=
  produceAllowance input output T+5*output.length+8

/-- One factor, without collection or record framing. The result is
already in the reverse-word representation expected by an arithmetic
callback. Reset before handing off, and preserve every outer port
except the payload. -/
theorem produceOneWith_eval (kernel : RetrievalFactorProducer.Code) (input output : List Bool) (T : Nat) (a : Data)
    (hclean : clean a) (hpacket : a.stacks 124 = input.reverse)
    (hfactor : ∀ b : RetrievalFactorProducer.Data, b.stacks 81 = input →
      (∀ i : Fin 123, i ≠ 81 → b.stacks i = []) →
      ∃ t c, Eval kernel t b c ∧ t ≤ T ∧ c.stacks 0 = output) :
    ∃ n b, Eval (produceOneWith kernel) n a b ∧ n ≤ produceAllowance input output T ∧
      clean b ∧ b.stacks 124 = output.reverse ∧
      (∀ i : Fin 126, 123 ≤ i.val → i ≠ 124 → b.stacks i = a.stacks i) ∧
      (∀ j : Fin 148, 145 ≤ j.val → b.regs j = a.regs j) := by
  obtain ⟨c,hc,hc124,hc81,hcf,hcr⟩ :=
    ArchiveTransfer.reverse_eval 124 81 142 143 (by decide) (by decide) a input hpacket (hclean 81)
  let localState := projectState factorRegs factorStacks c
  have hlocal : ∀ i : Fin 123, i ≠ 81 → localState.stacks i = [] := by
    intro i hi
    exact (hcf (factorStacks i)
      (by intro h; have := congrArg (fun j : Fin 126 => j.val) h; have := i.isLt; omega)
      (by intro h; exact hi (factorStacks_inj (show factorStacks i = factorStacks 81 from h)))).trans
      (hclean i)
  obtain ⟨t,z,hz,ht,hz0⟩ := hfactor localState hc81 hlocal
  let e := embedState factorRegs factorStacks c z
  have he := eval_liftCommand_from_state kernel 81 0
    factorRegs factorStacks c factorRegs_inj factorStacks_inj hz
  have hfstack (i : Fin 126) (hi : 123 ≤ i.val) : e.stacks i = c.stacks i := by
    apply embedState_stack_frame factorRegs factorStacks c z i
    rintro ⟨j,hj⟩
    have h := congrArg (fun x : Fin 126 => x.val) hj
    have hj' := j.isLt
    change j.val = i.val at h
    omega
  have hfreg (i : Fin 148) (hi : 142 ≤ i.val) : e.regs i = c.regs i := by
    apply embedState_register_frame factorRegs factorStacks c z i
    rintro ⟨j,hj⟩
    have h := congrArg (fun x : Fin 148 => x.val) hj
    have hj' := j.isLt
    change j.val = i.val at h
    omega
  have he0 : e.stacks 0 = output :=
    (embedState_stack factorRegs factorStacks c z factorStacks_inj 0).trans hz0
  obtain ⟨u,hu,hu0,hu124,huf,hur⟩ :=
    output_transfer_eval e output he0 ((hfstack 124 (by decide)).trans hc124)
  obtain ⟨w,b,hb,hw,hbs,hbr⟩ := ProducerFieldLoader.clearMany_eval 142 143 privatePorts u
  have hclean' : clean b := by
    intro i
    rw [hbs,ProducerFieldLoader.clearManyStacks_apply,
      if_pos ((privatePorts_mem _).mpr i.isLt)]
  have hkeep (i : Fin 126) (hi : 123 ≤ i.val) : b.stacks i = u.stacks i := by
    rw [hbs,ProducerFieldLoader.clearManyStacks_apply,if_neg]
    exact fun h => (Nat.not_lt.mpr hi) ((privatePorts_mem i).mp h)
  have hzlen (i : Fin 123) : (z.stacks i).length ≤ input.length+t+1 := by
    have h := RetrievalCandidateTraversal.trace_stack_growth
      (compiled kernel 81 0) (compiled_halt_trace hz 81 0) i
    change (z.stacks i).length ≤ (localState.stacks i).length+(t+1) at h
    by_cases hi : i = 81
    · subst i
      rw [show localState.stacks 81 = input from hc81] at h
      omega
    · rw [hlocal i hi] at h
      simp at h
      omega
  have hvlen (i : Fin 123) : (u.stacks (factorStacks i)).length ≤ input.length+T+1 := by
    by_cases hi : i = 0
    · subst i; rw [hu0]; simp
    · have h0 : factorStacks i ≠ 0 := fun h => hi (factorStacks_inj h)
      have h124 : factorStacks i ≠ 124 := by
        intro h
        have hv := congrArg (fun j : Fin 126 => j.val) h
        have hil := i.isLt
        omega
      rw [huf _ h0 h124,embedState_stack factorRegs factorStacks c z factorStacks_inj i]
      exact (hzlen i).trans (by omega)
  have hbound := ProducerWorkspaceReset.clearCost_le privatePorts u (input.length+T+1) (by
    intro i hi
    have hl := hvlen ⟨i.val,(privatePorts_mem i).mp hi⟩
    exact hl)
  have hplen : privatePorts.length = 123 := by simp [privatePorts]
  rw [hplen] at hbound
  refine ⟨_,b,hc.seq (he.seq (hu.seq hb)),?_,hclean',
    (hkeep 124 (by decide)).trans hu124,?_,?_⟩
  · unfold produceAllowance
    omega
  · intro i hi hne
    exact (hkeep i hi).trans ((huf i (by intro h; subst i; omega) hne).trans
      ((hfstack i hi).trans (hcf i hne (by intro h; subst i; omega))))
  · intro j hj
    have h1 : j ≠ 142 := by intro h; subst j; omega
    have h2 : j ≠ 143 := by intro h; subst j; omega
    exact (hbr j h1 h2).trans ((hur j h1 h2).trans
      ((hfreg j (by omega)).trans (hcr j h1 h2)))

theorem produceOne_eval (input output : List Bool) (T : Nat) (a : Data)
    (hclean : clean a) (hpacket : a.stacks 124 = input.reverse)
    (hfactor : ∀ b : RetrievalFactorProducer.Data, b.stacks 81 = input →
      (∀ i : Fin 123, i ≠ 81 → b.stacks i = []) →
      ∃ t c, Eval packetCommand t b c ∧ t ≤ T ∧ c.stacks 0 = output) :
    ∃ n b, Eval produceOne n a b ∧ n ≤ produceAllowance input output T ∧
      clean b ∧ b.stacks 124 = output.reverse ∧
      (∀ i : Fin 126, 123 ≤ i.val → i ≠ 124 → b.stacks i = a.stacks i) ∧
      (∀ j : Fin 148, 145 ≤ j.val → b.regs j = a.regs j) :=
  produceOneWith_eval packetCommand input output T a hclean hpacket hfactor

/-- Standalone collection is now just one specialization of the
single-factor producer. No second producer execution proof. -/
theorem callback_eval (input output : List Bool) (T : Nat) (a : Data)
    (src out : List Bool)
    (hclean : clean a)
    (hsource : a.stacks 123 = src) (hpacket : a.stacks 124 = input.reverse)
    (hout : a.stacks 125 = out)
    (htag : a.regs 145 = false) (hpres : a.regs 146 = true) (hfound : a.regs 147 = false)
    (hfactor : ∀ b : RetrievalFactorProducer.Data, b.stacks 81 = input →
      (∀ i : Fin 123, i ≠ 81 → b.stacks i = []) →
      ∃ t c, Eval packetCommand t b c ∧ t ≤ T ∧ c.stacks 0 = output) :
    ∃ n b, Eval callback n a b ∧ n ≤ visitAllowance input output T ∧
      clean b ∧ b.stacks 123 = src ∧ b.stacks 124 = [] ∧
      b.stacks 125 = true::(Encoding.frame output++out) ∧
      b.regs 145 = false ∧ b.regs 146 = true ∧ b.regs 147 = false := by
  obtain ⟨n,c,he,hn,hc,hp,hframe,hregs⟩ :=
    produceOne_eval input output T a hclean hpacket hfactor
  obtain ⟨b,hb,ho,hpay,hsrc,hr,hprivate⟩ := emit_eval c output out hp
    ((hframe 125 (by decide) (by decide)).trans hout)
  refine ⟨_,b,he.seq hb,?_,?_,hsrc.trans ((hframe 123 (by decide) (by decide)).trans hsource),
    hpay,ho,(hr 145 (by decide)).trans ((hregs 145 (by decide)).trans htag),
    (hr 146 (by decide)).trans ((hregs 146 (by decide)).trans hpres),
    (hr 147 (by decide)).trans ((hregs 147 (by decide)).trans hfound)⟩
  · unfold visitAllowance
    omega
  · intro i
    exact (hprivate i).trans (hc i)

/-- A record-stream contract is derived from the actual packet execution
theorem, using the existing remaining-input iterator. The collector is
reverse order by construction and never silently identified with forward
order. -/
theorem stream_eval {Job : Type} (jobs : List Job)
    (payload result : Job → List Bool) (cost : Job → Nat)
    (local_exec : ∀ j ∈ jobs, ∀ a : RetrievalFactorProducer.Data,
      a.stacks 81 = payload j → (∀ i : Fin 123, i ≠ 81 → a.stacks i = []) →
      ∃ t b, Eval packetCommand t a b ∧ t ≤ cost j ∧ b.stacks 0 = result j)
    (a : Data) (suffix : List Bool) (hclean : clean a)
    (hacc : a.stacks 125 = encodeRecords []) (v pr f : Bool) :
    ∃ n b, Eval command n
      (RecordPrograms.state outer a v pr f (encodeRecords (jobs.map payload)++suffix) []) b ∧
      n ≤ 3+IndexedRecordTraversal.budget payload
        (fun j => visitAllowance (payload j) (result j) (cost j)) jobs ∧
      clean b ∧ b.stacks 123 = suffix ∧ b.stacks 124 = [] ∧
      b.stacks 125 = encodeRecords (jobs.map result).reverse := by
  let invariant (todo : List Job) (base : Data) : Prop :=
    clean base ∧ ∃ done : List Job, done++todo = jobs ∧
      base.stacks 125 = encodeRecords (done.map result).reverse
  have hcontract : IndexedRecordTraversal.Contract outer callback payload
      (fun j => visitAllowance (payload j) (result j) (cost j)) invariant suffix := by
    intro j js base h
    obtain ⟨hc,done,hd,ha⟩ := h
    let src := encodeRecords (js.map payload)++suffix
    let start := RecordPrograms.state outer base false true false src (payload j).reverse
    have hcs : clean start := by
      intro i
      rw [RecordPrograms.state_stack_frame outer base false true false src (payload j).reverse
        (factorStacks i)]
      · exact hc i
      · intro h
        have hv := congrArg (fun x : Fin 126 => x.val) h
        have hi := i.isLt
        omega
      · intro h
        have hv := congrArg (fun x : Fin 126 => x.val) h
        have hi := i.isLt
        omega
    have hj : j ∈ jobs := by rw [← hd]; simp
    have hout : start.stacks 125 = encodeRecords (done.map result).reverse :=
      (RecordPrograms.state_stack_frame outer base false true false src (payload j).reverse
        125 (by decide) (by decide)).trans ha
    obtain ⟨n,b,he,hn,hcb,hs,hp,hb,hv,hpr,hf⟩ :=
      callback_eval (payload j) (result j) (cost j) start src
        (encodeRecords (done.map result).reverse) hcs
        (RecordPrograms.state_source _ _ _ _ _ _ _)
        (RecordPrograms.state_payload _ _ _ _ _ _ _) hout
        (RecordPrograms.state_tag _ _ _ _ _ _ _)
        (RecordPrograms.state_present _ _ _ _ _ _ _)
        (RecordPrograms.state_found _ _ _ _ _ _ _)
        (local_exec j hj)
    refine ⟨n,b,hn,⟨hcb,done++[j],?_,?_⟩,?_⟩
    · simpa [List.append_assoc] using hd
    · simpa [List.map_append,List.reverse_append,encodeRecords] using hb
    · rw [RecordPrograms.state_eq_self outer b false true false src [] hv hpr hf hs hp]
      exact he
  have hstart : invariant jobs a := ⟨hclean,[],by simp,hacc⟩
  obtain ⟨n,next,hn,hnext,he⟩ := IndexedRecordTraversal.iterate_run outer callback payload
    (fun j => visitAllowance (payload j) (result j) (cost j)) invariant suffix
    hcontract jobs a hstart v pr f
  obtain ⟨hc,done,hd,ha⟩ := hnext
  have hd' : done = jobs := by simpa using hd
  let b := RecordPrograms.state outer next false true false suffix []
  refine ⟨n,b,he,hn,?_,RecordPrograms.state_source _ _ _ _ _ _ _,
    RecordPrograms.state_payload _ _ _ _ _ _ _,?_⟩
  · intro i
    rw [RecordPrograms.state_stack_frame outer next false true false suffix [] (factorStacks i)]
    · exact hc i
    · intro h
      have hv := congrArg (fun x : Fin 126 => x.val) h
      have hi := i.isLt
      omega
    · intro h
      have hv := congrArg (fun x : Fin 126 => x.val) h
      have hi := i.isLt
      omega
  · rw [RecordPrograms.state_stack_frame outer next false true false suffix []
      125 (by decide) (by decide),ha,hd']


/-- Each job selects one actual prepared incidence and assignment. No
precomputed coefficient or polynomial is present in the input packet. -/
structure Job where
  incidence : Incidence
  axis : Nat
  remote : Bool
  assignment : List Bool
  advice : List Int

def jobHints (p : Prepared) (j : Job) : Hints :=
  unpack p.keys.length p.blocks.length j.advice

def jobPayload (p : Prepared) (j : Job) : List Bool :=
  RetrievalFactorProducer.incidencePacket p (jobHints p j) j.incidence
    j.axis j.remote j.assignment

def jobResult (p : Prepared) (j : Job) : List Bool :=
  encodeRecords (InsertionRecordIterator.records
    (linearPart p (jobHints p j) j.axis j.remote j.incidence (fun l => j.assignment[l]!)))

def jobCost (k H : Nat) (p : Prepared) (j : Job) : Nat :=
  let i := j.incidence
  let xs := p.placement.predicates[i.edge.1]!
  let es := RetrievalCandidateTraversal.candidates p.placement p.blocks[i.copy]!
  let vs := (jobHints p j)[i.copy]!
  let z := GIR.Linear.constant i.mask p.d (lookup (hintKeys i.mask.length p.d) vs)
  let q := es.filterMap (RetrievalCandidateTraversal.term i.mask p.d xs j.axis j.remote
    (fun l => j.assignment[l]!))
  ProducerFieldLoader.loadCost
    (RetrievalFactorProducer.packetFields i.mask p.d (2*k) xs j.axis j.remote j.assignment es vs)+5+
    RetrievalFactorProducer.factorAllowance
      (RetrievalFactorProducer.uniformScratch (2*k) (H+1) p.d)
      (2*k) 1 (4*k+1) p.d i.mask xs j.axis j.remote j.assignment es vs z q

def admittedJob (p : Prepared) (n k : Nat) (j : Job) : Prop :=
  j.incidence ∈ p.incidences ∧ j.axis < 2*k ∧ j.assignment.length = n ∧
    j.advice ∈ adviceVectors (hintDomains p)

/-- The geographic packet execution contract is independent of how its
output is consumed. Both the standalone stream and the fused fold use it. -/
theorem placed_job_eval (g k n d H : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (j : Job)
    (hj : admittedJob (prepare (place g k n (f.map (List.map Prod.fst))) d f) n k j)
    (base : RetrievalFactorProducer.Data)
    (hsrc : base.stacks 81 = jobPayload
      (prepare (place g k n (f.map (List.map Prod.fst))) d f) j)
    (hz : ∀ i : Fin 123, i ≠ 81 → base.stacks i = []) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    ∃ t b, Eval packetCommand t base b ∧ t ≤ jobCost k H p j ∧
      b.stacks 0 = jobResult p j := by
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  obtain ⟨hi,ha,hx,he⟩ := hj
  have hs : base.stacks 81 = RetrievalFactorProducer.incidencePacket p
      (jobHints p j) j.incidence j.axis j.remote j.assignment ++ [] := by
    simpa [jobPayload] using hsrc
  obtain ⟨t,b,ht,hcost,hout,_⟩ :=
    RetrievalFactorProducer.placed_packet_eval g k n d j.axis H f hg hcolor hv
      ha j.assignment hx j.advice he j.incidence hi j.remote base [] hs hz
  exact ⟨t,b,ht,hcost,hout⟩


/-- Concrete instantiation of the iterator, not an assumed implementation
of the mathematical polynomial generator. Admitted jobs are processed
with the existing fixed packet command and its derived geographic contract. -/
theorem placed_stream_eval (g k n d H : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (jobs : List Job) (hjobs : ∀ j ∈ jobs,
      admittedJob (prepare (place g k n (f.map (List.map Prod.fst))) d f) n k j)
    (a : Data) (suffix : List Bool) (hclean : clean a)
    (hacc : a.stacks 125 = encodeRecords []) (v pr found : Bool) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    ∃ t b, Eval command t
      (RecordPrograms.state outer a v pr found
        (encodeRecords (jobs.map (jobPayload p))++suffix) []) b ∧
      t ≤ 3+IndexedRecordTraversal.budget (jobPayload p)
        (fun j => visitAllowance (jobPayload p j) (jobResult p j) (jobCost k H p j)) jobs ∧
      clean b ∧ b.stacks 123 = suffix ∧ b.stacks 124 = [] ∧
      b.stacks 125 = encodeRecords (jobs.map (jobResult p)).reverse := by
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  apply stream_eval jobs (jobPayload p) (jobResult p) (jobCost k H p) _ a suffix hclean hacc v pr found
  intro j hj base hsrc hz
  exact placed_job_eval g k n d H f hg hcolor hv j (hjobs j hj) base hsrc hz

#print axioms placed_stream_eval

#print axioms produceOneWith_eval
#print axioms produceOne_eval
#print axioms callback_eval
#print axioms stream_eval
end GIR.Complexity.RetrievalFactorStream
