import GIR.Complexity.Machine.RetrievalFactorStream
import GIR.Complexity.Machine.MachineComposition
import GIR.Complexity.Machine.PolynomialAssemblyAdmission
import GIR.Complexity.Machine.OrderedPolynomialFold

/-! Fused retrieval and arithmetic. Each original packet visit produces
one reverse-word polynomial, immediately consumes it in the shared
arithmetic callback, and restores the two private workspaces. There is
no list of intermediate polynomial records, record reversal pass, or
second record traversal. Prefix order is the original packet order. -/
namespace GIR.Complexity.RetrievalAssembly
open GIR.Algebra GIR.Geography GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open PolynomialAssembly.Fold (word ready step admitted visitCost)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Data := StructuredProgram.State 225 184
abbrev Code := Cmd 225 184
def streamRegs : Fin 148 → Fin 225 := Fin.castAdd 77
def streamStacks : Fin 126 → Fin 184 := Fin.castAdd 58
def assemblyAliases (i : Fin 58) : Option (Fin 126) :=
  if i = 56 then some 124 else none
def assemblyRegs : Fin 77 → Fin 225 := MachineComposition.registers
def assemblyStacks : Fin 58 → Fin 184 := MachineComposition.stackMap assemblyAliases
theorem streamRegs_inj : Function.Injective streamRegs := Fin.castAdd_injective 148 77
theorem streamStacks_inj : Function.Injective streamStacks := Fin.castAdd_injective 126 58
theorem assemblyRegs_inj : Function.Injective assemblyRegs := MachineComposition.registers_inj
theorem assemblyStacks_inj : Function.Injective assemblyStacks := by
  apply MachineComposition.stackMap_inj
  intro i j k hi hj
  by_cases h : i = 56 <;> by_cases h' : j = 56 <;> simp_all [assemblyAliases]

theorem sharedPort : assemblyStacks 56 = streamStacks 124 :=
  MachineComposition.stackMap_shared assemblyAliases 56 124 (by decide)

theorem disjointStack (i : Fin 58) (hi : i ≠ 56) (j : Fin 126) :
    assemblyStacks i ≠ streamStacks j :=
  MachineComposition.stackMap_frame assemblyAliases i (by simp [assemblyAliases,hi]) j

theorem producerPrivate (j : Fin 126) (hj : j ≠ 124) (i : Fin 58) :
    streamStacks j ≠ assemblyStacks i := by
  by_cases hi : i = 56
  · subst i
    rw [sharedPort]
    exact fun h => hj (streamStacks_inj h)
  · exact (disjointStack i hi j).symm

def streamView (a : Data) := projectState streamRegs streamStacks a
def assemblyView (a : Data) := projectState assemblyRegs assemblyStacks a
def outer : RecordPrograms.Ports 225 184 where
  source := 123
  payload := 124
  tag := 145
  present := 146
  found := 147
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def produceWith (kernel : RetrievalFactorProducer.Code) : Code :=
  liftCommand (RetrievalFactorStream.produceOneWith kernel) 124 124 streamRegs streamStacks
abbrev produce : Code := produceWith RetrievalFactorProducer.packetCommand
def consume (mode : Bool) : Code :=
  liftCommand (PolynomialAssembly.Fold.callback mode) 56 0 assemblyRegs assemblyStacks
def callbackWith (kernel : RetrievalFactorProducer.Code) (mode : Bool) : Code :=
  .seq (produceWith kernel) (consume mode)
def commandWith (kernel : RetrievalFactorProducer.Code) (mode : Bool) : Code :=
  RecordPrograms.iterate outer (callbackWith kernel mode)
abbrev callback := callbackWith RetrievalFactorProducer.packetCommand
abbrev command := commandWith RetrievalFactorProducer.packetCommand

def invariant (W : Nat) (a : Data) (p : Poly) : Prop :=
  RetrievalFactorStream.clean (streamView a) ∧ ready W (assemblyView a) p

def visitAllowance (input : List Bool) (q : Poly) (T U : Nat) : Nat :=
  RetrievalFactorStream.produceAllowance input (word q) T + U + 2

/-- One physical packet-to-accumulator update. The input parser controls
and unread packet source survive both calls. The producer and arithmetic
workspaces are restored without ever serializing a collection. -/
theorem callbackWith_eval (kernel : RetrievalFactorProducer.Code) (mode : Bool) (H W C D E B : Nat)
    (input : List Bool) (p q : Poly) (T U : Nat) (a : Data)
    (hr : invariant W a p) (hp : a.stacks 124 = input.reverse)
    (ha : admitted mode H W C D E B p q)
    (hu : visitCost mode H W C D E B p q ≤ U)
    (hfactor : ∀ b : RetrievalFactorProducer.Data, b.stacks 81 = input →
      (∀ i : Fin 123, i ≠ 81 → b.stacks i = []) →
      ∃ n z, Eval kernel n b z ∧
        n ≤ T ∧ z.stacks 0 = word q) :
    ∃ n b, Eval (callbackWith kernel mode) n a b ∧ n ≤ visitAllowance input q T U ∧
      invariant W b (step mode p q) ∧ b.stacks 123 = a.stacks 123 ∧
      b.stacks 124 = [] ∧ (∀ j : Fin 148, 145 ≤ j.val →
        b.regs (streamRegs j) = a.regs (streamRegs j)) := by
  obtain ⟨t,z,he,ht,hclean,hpayload,hframe,hctrl⟩ :=
    RetrievalFactorStream.produceOneWith_eval kernel input (word q) T (streamView a)
      hr.1 hp hfactor
  let c := embedState streamRegs streamStacks a z
  have hf (i : Fin 58) (hi : i ≠ 56) :
      (assemblyView c).stacks i = (assemblyView a).stacks i :=
    MachineComposition.stack_frame streamRegs streamStacks assemblyRegs assemblyStacks
      a z i (disjointStack i hi)
  have hready : ready W (assemblyView c) p := by
    refine ⟨(hf 0 (by decide)).trans hr.2.1,
      (hf 52 (by decide)).trans hr.2.2.1,(hf 57 (by decide)).trans hr.2.2.2.1,?_⟩
    intro i hi
    have hl := ((PolynomialAssembly.Fold.scratch_mem i).mp hi).1
    have hn : i ≠ 56 := by intro h; subst i; omega
    exact (hf i hn).trans (hr.2.2.2.2 i hi)
  have hq : (assemblyView c).stacks 56 = (word q).reverse :=
    (MachineComposition.stack_shared streamRegs streamStacks assemblyRegs assemblyStacks
      a z streamStacks_inj 56 124 sharedPort).trans hpayload
  obtain ⟨u,y,hy,hycost,hyready,_,hy56,_⟩ :=
    PolynomialAssembly.Fold.callback_eval mode H W C D E B p q
      (assemblyView c) hready hq ha
  let b := embedState assemblyRegs assemblyStacks c y
  obtain ⟨hb,hview⟩ := MachineComposition.seq_eval
    (RetrievalFactorStream.produceOneWith kernel) (PolynomialAssembly.Fold.callback mode)
    124 124 56 0 streamRegs streamStacks assemblyRegs assemblyStacks
    streamRegs_inj streamStacks_inj assemblyRegs_inj assemblyStacks_inj
    a z y t u he hy
  have hleft (i : Fin 126) (hi : i ≠ 124) :
      (streamView b).stacks i = z.stacks i := by
    rw [MachineComposition.stack_frame assemblyRegs assemblyStacks streamRegs streamStacks
      c y i (producerPrivate i hi)]
    exact embedState_stack streamRegs streamStacks a z streamStacks_inj i
  have hright : assemblyView b = y := hview
  have hclean' : RetrievalFactorStream.clean (streamView b) := by
    intro i
    rw [hleft (RetrievalFactorStream.factorStacks i)]
    · exact hclean i
    · intro h
      have hv := congrArg (fun x : Fin 126 => x.val) h
      have hi := i.isLt
      change i.val = 124 at hv
      omega
  have hsrc : b.stacks 123 = a.stacks 123 :=
    (hleft 123 (by decide)).trans (hframe 123 (by decide) (by decide))
  have hpay : b.stacks 124 = [] := by
    change b.stacks (streamStacks 124) = []
    rw [← sharedPort]
    exact (embedState_stack assemblyRegs assemblyStacks c y assemblyStacks_inj 56).trans hy56
  have hregs (j : Fin 148) (hj : 145 ≤ j.val) :
      b.regs (streamRegs j) = a.regs (streamRegs j) := by
    have h := MachineComposition.register_frame assemblyRegs assemblyStacks
      streamRegs streamStacks c y j
      (fun i => (MachineComposition.registers_frame i j).symm)
    exact h.trans ((embedState_register streamRegs streamStacks a z streamRegs_inj j).trans
      (hctrl j hj))
  refine ⟨_,b,hb,?_,⟨hclean',by rw [hright]; exact hyready⟩,hsrc,hpay,hregs⟩
  unfold visitAllowance
  omega

/-- Framing the parser changes neither the producer's scratch nor the
arithmetic accumulator/width. The only shared port is the payload. -/
theorem invariant_state (W : Nat) (a : Data) (p : Poly) (v pr f : Bool)
    (src payload : List Bool) (h : invariant W a p) :
    invariant W (RecordPrograms.state outer a v pr f src payload) p := by
  have hf (i : Fin 184) (hsrc : i ≠ 123) (hpay : i ≠ 124) :=
    RecordPrograms.state_stack_frame outer a v pr f src payload i hsrc hpay
  have hfirst (i : Fin 123) :
      (RecordPrograms.state outer a v pr f src payload).stacks
        (streamStacks (RetrievalFactorStream.factorStacks i)) =
      a.stacks (streamStacks (RetrievalFactorStream.factorStacks i)) := by
    have hi := i.isLt
    apply hf <;> intro he <;>
      have hv := congrArg (fun j : Fin 184 => j.val) he <;>
      change i.val = _ at hv <;> omega
  have hsecond (i : Fin 58) (hi : i ≠ 56) :
      (assemblyView (RecordPrograms.state outer a v pr f src payload)).stacks i =
        (assemblyView a).stacks i := by
    apply hf
    · exact disjointStack i hi 123
    · exact disjointStack i hi 124
  refine ⟨fun i => (hfirst i).trans (h.1 i),
    (hsecond 0 (by decide)).trans h.2.1,
    (hsecond 52 (by decide)).trans h.2.2.1,
    (hsecond 57 (by decide)).trans h.2.2.2.1,?_⟩
  intro i hi
  have hl := ((PolynomialAssembly.Fold.scratch_mem i).mp hi).1
  have hn : i ≠ 56 := by intro he; subst i; omega
  exact (hsecond i hn).trans (h.2.2.2.2 i hi)

/-- The existing ordered-prefix iterator directly folds geographic jobs,
rather than first constructing the list of their polynomial outputs. -/
theorem fold_eval {Job : Type} (kernel : RetrievalFactorProducer.Code) (mode : Bool) (H W C D E B U : Nat)
    (jobs : List Job) (payload : Job → List Bool) (factor : Job → Poly)
    (cost : Job → Nat) (initial : Poly)
    (hfactor : ∀ j ∈ jobs, ∀ a : RetrievalFactorProducer.Data,
      a.stacks 81 = payload j → (∀ i : Fin 123, i ≠ 81 → a.stacks i = []) →
      ∃ t z, Eval kernel t a z ∧
        t ≤ cost j ∧ z.stacks 0 = word (factor j))
    (hadm : ∀ pre j rest, jobs = pre++j::rest →
      admitted mode H W C D E B
        (pre.foldl (fun p x => step mode p (factor x)) initial) (factor j) ∧
      visitCost mode H W C D E B
        (pre.foldl (fun p x => step mode p (factor x)) initial) (factor j) ≤ U)
    (a : Data) (hr : invariant W a initial) (suffix : List Bool) (v pr f : Bool) :
    ∃ n b, Eval (commandWith kernel mode) n
        (RecordPrograms.state outer a v pr f (encodeRecords (jobs.map payload)++suffix) []) b ∧
      n ≤ 3+MeasuredPolynomialFold.budget payload
        (fun j => visitAllowance (payload j) (factor j) (cost j) U) jobs ∧
      invariant W b (jobs.foldl (fun p x => step mode p (factor x)) initial) ∧
      b.stacks 123 = suffix ∧ b.stacks 124 = [] := by
  let advance := fun p j => step mode p (factor j)
  let allowance := fun j => visitAllowance (payload j) (factor j) (cost j) U
  have hc : OrderedPolynomialFold.PrefixContract outer (callbackWith kernel mode)
      payload advance (invariant W) allowance jobs initial := by
    intro pre j rest hsplit base tail hb
    let d := RecordPrograms.state outer base false true false tail (payload j).reverse
    have hmem : j ∈ jobs := by rw [hsplit]; simp
    obtain ⟨ha,hu⟩ := hadm pre j rest hsplit
    obtain ⟨t,z,he,ht,hz,hsrc,hpay,hregs⟩ :=
      callbackWith_eval kernel mode H W C D E B (payload j) _ (factor j) (cost j) U d
        (invariant_state W base _ false true false tail (payload j).reverse hb)
        (RecordPrograms.state_payload _ _ _ _ _ _ _) ha hu (hfactor j hmem)
    refine ⟨t,z,ht,hz,?_⟩
    rw [RecordPrograms.state_eq_self outer z false true false tail []
      ((hregs 145 (by decide)).trans (RecordPrograms.state_tag _ _ _ _ _ _ _))
      ((hregs 146 (by decide)).trans (RecordPrograms.state_present _ _ _ _ _ _ _))
      ((hregs 147 (by decide)).trans (RecordPrograms.state_found _ _ _ _ _ _ _))
      (hsrc.trans (RecordPrograms.state_source _ _ _ _ _ _ _)) hpay]
    exact he
  obtain ⟨n,next,hn,hnext,he⟩ := OrderedPolynomialFold.iterate_eval outer (callbackWith kernel mode)
    payload advance (invariant W) allowance jobs initial hc suffix a hr v pr f
  let b := RecordPrograms.state outer next false true false suffix []
  exact ⟨n,b,he,hn,invariant_state W next _ false true false suffix [] hnext,
    RecordPrograms.state_source _ _ _ _ _ _ _,RecordPrograms.state_payload _ _ _ _ _ _ _⟩

def jobPoly (p : Prepared) (j : RetrievalFactorStream.Job) : Poly :=
  linearPart p (RetrievalFactorStream.jobHints p j) j.axis j.remote j.incidence
    (fun l => j.assignment[l]!)

theorem jobResult_word (p : Prepared) (j : RetrievalFactorStream.Job) :
    RetrievalFactorStream.jobResult p j = word (jobPoly p j) := by
  simp only [RetrievalFactorStream.jobResult,word,jobPoly,
    InsertionRecordIterator.records,MeasuredPolynomialFold.encodeTerm,List.map_map,
    Function.comp_def]

/-- Geographic specialization. The only serialized input is the packet
stream; no factor collector or polynomial stream is supplied. -/
theorem placed_eval (mode : Bool) (g k n d J H W C D E B U : Nat)
    (f : GIR.CNF.Formula) (hg : 0 < g) (hcolor : g ≤ 2^J)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (jobs : List RetrievalFactorStream.Job) (initial : Poly)
    (hjobs : ∀ j ∈ jobs,
      RetrievalFactorStream.admittedJob (prepare (place g k n (f.map (List.map Prod.fst))) d f) n k j)
    (a : Data) (hr : invariant W a initial)
    (hsrc : let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
      a.stacks 123 = encodeRecords (jobs.map (RetrievalFactorStream.jobPayload p)))
    (hpayload : a.stacks 124 = [])
    (hadm : let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
      ∀ pre j rest, jobs = pre++j::rest →
        admitted mode H W C D E B
          (pre.foldl (fun a x => step mode a (jobPoly p x)) initial) (jobPoly p j) ∧
        visitCost mode H W C D E B
          (pre.foldl (fun a x => step mode a (jobPoly p x)) initial) (jobPoly p j) ≤ U) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    ∃ t b, Eval (command mode) t a b ∧
      t ≤ 3+MeasuredPolynomialFold.budget (RetrievalFactorStream.jobPayload p)
        (fun j => visitAllowance (RetrievalFactorStream.jobPayload p j)
          (jobPoly p j) (RetrievalFactorStream.jobCost k J p j) U) jobs ∧
      invariant W b ((jobs.map (jobPoly p)).foldl (step mode) initial) ∧
      b.stacks 123 = [] ∧ b.stacks 124 = [] := by
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  have hfactor (j : RetrievalFactorStream.Job) (hj : j ∈ jobs)
      (base : RetrievalFactorProducer.Data)
      (hs : base.stacks 81 = RetrievalFactorStream.jobPayload p j)
      (hz : ∀ i : Fin 123, i ≠ 81 → base.stacks i = []) :
      ∃ t z, Eval RetrievalFactorProducer.packetCommand t base z ∧
        t ≤ RetrievalFactorStream.jobCost k J p j ∧ z.stacks 0 = word (jobPoly p j) := by
    obtain ⟨t,z,he,ht,hout⟩ := RetrievalFactorStream.placed_job_eval g k n d J f
      hg hcolor hv j (hjobs j hj) base hs hz
    exact ⟨t,z,he,ht,hout.trans (jobResult_word p j)⟩
  obtain ⟨t,b,he,ht,hb,hs,hpay⟩ := fold_eval RetrievalFactorProducer.packetCommand mode H W C D E B U jobs
    (RetrievalFactorStream.jobPayload p) (jobPoly p) (RetrievalFactorStream.jobCost k J p)
    initial hfactor hadm a hr [] (a.regs 145) (a.regs 146) (a.regs 147)
  rw [RecordPrograms.state_eq_self outer a (a.regs 145) (a.regs 146) (a.regs 147)
    (encodeRecords (jobs.map (RetrievalFactorStream.jobPayload p))++[]) []
    rfl rfl rfl (by simpa using hsrc) hpayload] at he
  exact ⟨t,b,he,ht,by simpa only [List.foldl_map] using hb,hs,hpay⟩


/-- Uniform product specialization of the fused loop. This is shared
by literal products and cluster clause products. The only producer
assumption is an actual execution of the fixed packet kernel, with its
measured cost and exact output. -/
theorem product_eval {Job : Type} (kernel : RetrievalFactorProducer.Code)
    (W D A : Nat) (jobs : List Job) (payload : Job → List Bool)
    (factor : Job → Poly) (cost : Job → Nat)
    (hfactor : ∀ j ∈ jobs, ∀ a : RetrievalFactorProducer.Data,
      a.stacks 81 = payload j → (∀ i : Fin 123, i ≠ 81 → a.stacks i = []) →
      ∃ t z, Eval kernel t a z ∧ t ≤ cost j ∧ z.stacks 0 = word (factor j))
    (hf : ∀ j ∈ jobs, KeysWithin (BoundedKey W D) (factor j) ∧
      (keys (factor j)).Nodup ∧ coefficientMass (factor j) ≤ 2^A)
    (a : Data) (hr : invariant W a (scalar W 1))
    (suffix : List Bool) (v pr found : Bool) :
    let G := jobs.length*D
    let B := A*jobs.length
    let H := BatchVolumeArithmetic.upperExponent G
    let U := PolynomialAssembly.Fold.uniformVisit true H W B G D B
      ((G+1)^W) ((D+1)^W) (PolynomialAssembly.Fold.archiveBound W G B)
      (PolynomialAssembly.Fold.archiveBound W D A)
    ∃ n b, Eval (commandWith kernel true) n
        (RecordPrograms.state outer a v pr found (encodeRecords (jobs.map payload)++suffix) []) b ∧
      n ≤ 3+MeasuredPolynomialFold.budget payload
        (fun j => visitAllowance (payload j) (factor j) (cost j) U) jobs ∧
      invariant W b (product W (jobs.map factor)) ∧
      b.stacks 123 = suffix ∧ b.stacks 124 = [] := by
  let G := jobs.length*D
  let B := A*jobs.length
  let H := BatchVolumeArithmetic.upperExponent G
  let U := PolynomialAssembly.Fold.uniformVisit true H W B G D B
    ((G+1)^W) ((D+1)^W) (PolynomialAssembly.Fold.archiveBound W G B)
    (PolynomialAssembly.Fold.archiveBound W D A)
  have hitems : ∀ p ∈ jobs.map factor, KeysWithin (BoundedKey W D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^A := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact hf j hj
  have hadm : ∀ pre j rest, jobs = pre++j::rest →
      admitted true H W B G D B
        (pre.foldl (fun p x => step true p (factor x)) (scalar W 1)) (factor j) ∧
      visitCost true H W B G D B
        (pre.foldl (fun p x => step true p (factor x)) (scalar W 1)) (factor j) ≤ U := by
    intro pre j rest h
    have hm : jobs.map factor = pre.map factor ++ factor j :: rest.map factor := by
      rw [h,List.map_append,List.map_cons]
    have hp := PolynomialAssembly.Fold.product_prefix_uniform W D A (jobs.map factor)
      hitems (pre.map factor) (factor j) (rest.map factor) hm
    simpa only [List.length_map,List.foldl_map,G,B,H,U] using hp
  obtain ⟨n,b,he,hn,hb,hs,hp⟩ := fold_eval kernel true H W B G D B U jobs payload
    factor cost (scalar W 1) hfactor hadm a hr suffix v pr found
  exact ⟨n,b,he,hn,by simpa only [product,List.foldl_map,step,if_true] using hb,hs,hp⟩


/-- Uniform summation uses exactly the same physical producer loop as
multiplication. Each visit consumes one admitted assignment contribution.
The sum may cancel, but its prefix cost is bounded using absolute mass. -/
theorem sum_eval {Job : Type} (kernel : RetrievalFactorProducer.Code)
    (W D A B : Nat) (jobs : List Job) (payload : Job → List Bool)
    (factor : Job → Poly) (cost : Job → Nat)
    (hfactor : ∀ j ∈ jobs, ∀ a : RetrievalFactorProducer.Data,
      a.stacks 81 = payload j → (∀ i : Fin 123, i ≠ 81 → a.stacks i = []) →
      ∃ t z, Eval kernel t a z ∧ t ≤ cost j ∧ z.stacks 0 = word (factor j))
    (hf : ∀ j ∈ jobs, KeysWithin (BoundedKey W D) (factor j) ∧
      (keys (factor j)).Nodup ∧ coefficientMass (factor j) ≤ 2^A)
    (hm : jobs.length*2^A ≤ 2^B)
    (a : Data) (hr : invariant W a [])
    (suffix : List Bool) (v pr found : Bool) :
    let H := BatchVolumeArithmetic.upperExponent D
    let U := PolynomialAssembly.Fold.uniformVisit false H W B D D B
      ((D+1)^W) ((D+1)^W) (PolynomialAssembly.Fold.archiveBound W D B)
      (PolynomialAssembly.Fold.archiveBound W D A)
    ∃ n b, Eval (commandWith kernel false) n
        (RecordPrograms.state outer a v pr found (encodeRecords (jobs.map payload)++suffix) []) b ∧
      n ≤ 3+MeasuredPolynomialFold.budget payload
        (fun j => visitAllowance (payload j) (factor j) (cost j) U) jobs ∧
      invariant W b ((jobs.map factor).foldl add []) ∧
      b.stacks 123 = suffix ∧ b.stacks 124 = [] := by
  let H := BatchVolumeArithmetic.upperExponent D
  let U := PolynomialAssembly.Fold.uniformVisit false H W B D D B
    ((D+1)^W) ((D+1)^W) (PolynomialAssembly.Fold.archiveBound W D B)
    (PolynomialAssembly.Fold.archiveBound W D A)
  have hitems : ∀ p ∈ jobs.map factor, KeysWithin (BoundedKey W D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^A := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact hf j hj
  have hadm : ∀ pre j rest, jobs = pre++j::rest →
      admitted false H W B D D B
        (pre.foldl (fun p x => step false p (factor x)) []) (factor j) ∧
      visitCost false H W B D D B
        (pre.foldl (fun p x => step false p (factor x)) []) (factor j) ≤ U := by
    intro pre j rest h
    have he : jobs.map factor = pre.map factor ++ factor j :: rest.map factor := by
      rw [h,List.map_append,List.map_cons]
    have hp := PolynomialAssembly.Fold.sum_prefix_uniform W D A B (jobs.map factor)
      hitems (by simpa only [List.length_map] using hm) (pre.map factor) (factor j)
      (rest.map factor) he
    simpa only [List.foldl_map,H,U] using hp
  obtain ⟨n,b,he,hn,hb,hs,hp⟩ := fold_eval kernel false H W B D D B U jobs payload
    factor cost [] hfactor hadm a hr suffix v pr found
  exact ⟨n,b,he,hn,by simpa only [List.foldl_map,step,Bool.false_eq_true,if_false] using hb,hs,hp⟩

#print axioms sum_eval

#print axioms product_eval

#print axioms callbackWith_eval
#print axioms fold_eval
#print axioms placed_eval
end GIR.Complexity.RetrievalAssembly
