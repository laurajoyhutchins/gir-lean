import GIR.Complexity.Machine.GuardedAssignment
import GIR.Complexity.Machine.FusedProductInitialization
import GIR.Complexity.Machine.ProducerFieldSequence

/-! Measured initialization of the checked assignment producer.
The packet contains the width, raw hint equations and tagged factor
packets. The checker starts at true (the conjunction identity), while
the product starts at the physically generated scalar one. Neither
a computed acceptance bit nor an assignment polynomial is supplied. -/
namespace GIR.Complexity.AssignmentPacket
open GIR.Algebra GIR.Geography GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open GuardedAssignment (Data Code productView checkView productRegs productStacks checkStacks outputPort)
open PolynomialAssembly.Fold (word)
set_option maxHeartbeats 4000000

def inputPort : Fin 310 := 241
def loader : RecordPrograms.Ports 394 310 where
  source := inputPort
  payload := 298
  tag := 0
  present := 1
  found := 2
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def widthPort : Fin 310 := productStacks (FusedPolynomialProducer.assemblyStacks 239 52)
def factorPort : Fin 310 := productStacks (FusedPolynomialProducer.source 239)
def equationPort : Fin 310 := checkStacks 7
def conjunctionPort : Fin 310 := checkStacks 9

def fields (W : Nat) (es : List LocalHintEquation.Equation) (fs : List (List Bool)) :
    List (Fin 310 × List Bool) :=
  [(widthPort,List.replicate W true),(factorPort,encodeRecords fs),
   (equationPort,encodeRecords (es.map LocalHintEquation.payload)),(conjunctionPort,[true])]
def packet (W : Nat) (es : List LocalHintEquation.Equation) (fs : List (List Bool)) : List Bool :=
  encodeRecords ((fields W es fs).map Prod.snd)
def load : Code := ProducerFieldLoader.loadFields loader [widthPort,factorPort,equationPort,conjunctionPort]
def seed : Code := liftCommand (FusedProductInitialization.command 297 239)
  (FusedPolynomialProducer.assemblyStacks 239 52) (FusedPolynomialProducer.assemblyStacks 239 0)
  productRegs productStacks
def initializeCommand : Code := .seq load seed
def command : Code := .seq initializeCommand GuardedAssignment.command
def allowance (W : Nat) (es : List LocalHintEquation.Equation) (fs : List (List Bool)) : Nat :=
  ProducerFieldLoader.loadCost (fields W es fs)+3+PolynomialAssembly.constantAllowance W true

theorem load_eval (W : Nat) (es : List LocalHintEquation.Equation) (fs : List (List Bool))
    (a : Data) (hs : a.stacks inputPort = packet W es fs)
    (hz : ∀ i : Fin 310, i ≠ inputPort → a.stacks i = []) :
    ∃ b, Eval load (ProducerFieldLoader.loadCost (fields W es fs)) a b ∧
      b.stacks widthPort = List.replicate W true ∧
      b.stacks factorPort = encodeRecords fs ∧
      b.stacks equationPort = encodeRecords (es.map LocalHintEquation.payload) ∧
      b.stacks conjunctionPort = [true] ∧
      (∀ i : Fin 310, i ≠ inputPort → i ≠ widthPort → i ≠ factorPort →
        i ≠ equationPort → i ≠ conjunctionPort → b.stacks i = []) := by
  let entries := fields W es fs
  have hports : entries.map Prod.fst = [widthPort,factorPort,equationPort,conjunctionPort] := rfl
  have hdis : ∀ e ∈ entries, e.1 ≠ loader.source ∧ e.1 ≠ loader.payload := by
    intro e he
    have hm : e.1 ∈ [widthPort,factorPort,equationPort,conjunctionPort] := by
      rw [← hports]; exact List.mem_map.mpr ⟨e,he,rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h | h | h | h <;> rw [h] <;> decide
  obtain ⟨b,he,_,hp,hfields,hframe,_⟩ :=
    ProducerFieldLoader.loadFields_eval loader entries a [] (by simpa [packet,entries] using hs)
      (hz 298 (by decide)) (by rw [hports]; decide) hdis
      (fun e he => hz e.1 (hdis e he).1)
  rw [hports] at he
  refine ⟨b,he,hfields _ (by simp [entries,fields]),hfields _ (by simp [entries,fields]),
    hfields _ (by simp [entries,fields]),hfields _ (by simp [entries,fields]),?_⟩
  intro i hi hw hf heq hc
  by_cases h : i = loader.payload
  · subst i; exact hp
  · exact (hframe i hi h (by rw [hports]; simp [hw,hf,heq,hc])).trans (hz i hi)

theorem seed_port_range (i : Fin 55) :
    (FusedProductInitialization.stacks 239 i).val = 242+i.val := by
  have hi := i.isLt
  have hn : PolynomialAssembly.Fold.stacks i ≠ 56 := by
    intro h
    have he := congrArg Fin.val h
    change i.val = 56 at he
    omega
  simp [FusedProductInitialization.stacks,FusedPolynomialProducer.assemblyStacks,
    MachineComposition.stackMap,FusedPolynomialProducer.assemblyAliases,hn,
    PolynomialAssembly.Fold.stacks]

theorem initialize_eval (W : Nat) (es : List LocalHintEquation.Equation) (fs : List (List Bool))
    (a : Data) (hs : a.stacks inputPort = packet W es fs)
    (hz : ∀ i : Fin 310, i ≠ inputPort → a.stacks i = []) :
    ∃ n b, Eval initializeCommand n a b ∧ n ≤ allowance W es fs ∧
      FusedPolynomialProducer.invariant W (productView b) (scalar W 1) ∧
      (productView b).stacks (FusedPolynomialProducer.source 239) = encodeRecords fs ∧
      (productView b).stacks (FusedPolynomialProducer.payload 239) = [] ∧
      LocalChecksMachine.ready (checkView b) true ∧
      (checkView b).stacks 7 = encodeRecords (es.map LocalHintEquation.payload) ∧
      (checkView b).stacks 8 = [] := by
  obtain ⟨c,hc,hw,hf,heq,hcon,hblank⟩ := load_eval W es fs a hs hz
  have hlo (i : Fin 310) (hi : i.val < 239) : c.stacks i = [] := by
    apply hblank <;> intro h <;> have hv := congrArg Fin.val h <;>
      simp [inputPort,widthPort,factorPort,equationPort,conjunctionPort,
        GuardedAssignment.productStacks,GuardedAssignment.checkStacks,
        FusedPolynomialProducer.source,PacketProducer.source,
        FusedPolynomialProducer.streamStacks,FusedPolynomialProducer.assemblyStacks,
        FusedPolynomialProducer.assemblyAliases,MachineComposition.stackMap] at hv <;> omega
  have hseed : FusedProductInitialization.unseeded W (productView c) := by
    refine ⟨?_,hw,?_,?_⟩
    · intro i
      apply hlo
      exact i.isLt
    · exact hblank 299 (by decide) (by decide) (by decide) (by decide) (by decide)
    · intro i hi
      change c.stacks (productStacks (FusedProductInitialization.stacks 239 i)) = []
      have hr := seed_port_range i
      apply hblank
      · intro h; have he := congrArg Fin.val h; change (FusedProductInitialization.stacks 239 i).val = 241 at he; omega
      · intro h
        exact hi (FusedProductInitialization.stacks_inj 239 (GuardedAssignment.productStacks_inj h))
      · intro h; have he := congrArg Fin.val h; change (FusedProductInitialization.stacks 239 i).val = 239 at he; omega
      · intro h; have he := congrArg Fin.val h; change (FusedProductInitialization.stacks 239 i).val = 307 at he; have := i.isLt; omega
      · intro h; have he := congrArg Fin.val h; change (FusedProductInitialization.stacks 239 i).val = 309 at he; have := i.isLt; omega
  obtain ⟨t,z,he,ht,hready,hframe⟩ := FusedProductInitialization.command_eval W (productView c) hseed
  let b := embedState productRegs productStacks c z
  have hb := eval_liftCommand_from_state (FusedProductInitialization.command 297 239)
    (FusedPolynomialProducer.assemblyStacks 239 52) (FusedPolynomialProducer.assemblyStacks 239 0)
    productRegs productStacks c GuardedAssignment.productRegs_inj GuardedAssignment.productStacks_inj he
  have hview : productView b = z :=
    projectState_embed productRegs productStacks c z GuardedAssignment.productRegs_inj GuardedAssignment.productStacks_inj
  have hcheck (i : Fin 10) : (checkView b).stacks i = (checkView c).stacks i := by
    apply MachineComposition.stack_frame productRegs productStacks GuardedAssignment.checkRegs checkStacks c z i
    intro j h
    have hv := congrArg Fin.val h
    have hj := j.isLt
    change 300+i.val = j.val at hv
    omega
  have hsrc : z.stacks (FusedPolynomialProducer.source 239) = encodeRecords fs :=
    (hframe _ (fun i => FusedProductInitialization.stack_private 239 i (PacketProducer.source 239))).trans hf
  have hpay : z.stacks (FusedPolynomialProducer.payload 239) = [] :=
    (hframe _ (fun i => FusedProductInitialization.stack_private 239 i (PacketProducer.payload 239))).trans
      (hblank 240 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨_,b,hc.seq hb,by unfold allowance; omega,by rw [hview]; exact hready,
    by rw [hview]; exact hsrc,by rw [hview]; exact hpay,?_,(hcheck 7).trans heq,
    (hcheck 8).trans (hblank 308 (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  refine ⟨?_,(hcheck 9).trans hcon⟩
  intro i
  refine (hcheck (PacketProducer.localStacks 7 i)).trans ?_
  change c.stacks (checkStacks (PacketProducer.localStacks 7 i)) = []
  have hi := i.isLt
  apply hblank <;> intro h <;> have hv := congrArg Fin.val h <;>
    change 300+i.val = _ at hv <;> omega


/-- A prepared assignment contains its equation stream and the ordered
mixed factor jobs, never their result polynomials. -/
structure Job where
  equations : List LocalHintEquation.Equation
  factors : List ClusterFactor.Job

def jobPayload (k : Nat) (p : Prepared) (j : Job) : List Bool :=
  packet (2*k) j.equations (j.factors.map (ClusterFactor.payload k p))
def jobProduct (k : Nat) (p : Prepared) (j : Job) : Poly :=
  product (2*k) (j.factors.map (ClusterFactor.value k p))
def jobValue (k : Nat) (p : Prepared) (j : Job) : Poly :=
  GuardedAssignment.value (j.equations.all LocalHintEquation.holds) (jobProduct k p j)
def prepCost (k : Nat) (p : Prepared) (j : Job) : Nat :=
  allowance (2*k) j.equations (j.factors.map (ClusterFactor.payload k p))
def productCost (k H D : Nat) (p : Prepared) (j : Job) : Nat :=
  let W := 2*k
  let A := (4*k+2)*D+1
  let G := j.factors.length*D
  let B := A*j.factors.length
  let U := PolynomialAssembly.Fold.uniformVisit true
    (BatchVolumeArithmetic.upperExponent G) W B G D B
    ((G+1)^W) ((D+1)^W) (PolynomialAssembly.Fold.archiveBound W G B)
    (PolynomialAssembly.Fold.archiveBound W D A)
  3+MeasuredPolynomialFold.budget (ClusterFactor.payload k p)
    (fun f => FusedPolynomialProducer.visitAllowance 239 (ClusterFactor.payload k p f)
      (ClusterFactor.value k p f) (ClusterFactor.cost k H p f) U) j.factors

theorem prepared_job_eval (g k n d H D : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (j : Job)
    (hj : ∀ l ∈ j.factors, ClusterFactor.admittedJob
      (prepare (place g k n (f.map (List.map Prod.fst))) d f) n k D l)
    (a : Data)
    (hs : a.stacks inputPort = jobPayload k
      (prepare (place g k n (f.map (List.map Prod.fst))) d f) j)
    (hz : ∀ i : Fin 310, i ≠ inputPort → a.stacks i = []) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    ∃ t b, Eval initializeCommand t a b ∧ t ≤ prepCost k p j ∧
      LocalChecksMachine.ready (checkView b) true ∧
      (checkView b).stacks 7 = encodeRecords (j.equations.map LocalHintEquation.payload) ∧
      (checkView b).stacks 8 = [] ∧ (b.stacks outputPort).length ≤ (word (scalar (2*k) 1)).length ∧
      (∃ u z, Eval GuardedAssignment.productCommand u (productView b) z ∧
        u ≤ productCost k H D p j ∧
        z.stacks (FusedPolynomialProducer.assemblyStacks 239 0) = word (jobProduct k p j)) := by
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  obtain ⟨t,b,he,ht,hr,hsrc,hpay,hcheck,heq,hcheckpay⟩ :=
    initialize_eval (2*k) j.equations (j.factors.map (ClusterFactor.payload k p)) a hs hz
  let base := productView b
  obtain ⟨u,z,hz',hu,hout,_,_⟩ := ClusterFactor.placed_product_eval g k n d H D f
    hg hcolor hv j.factors hj base hr [] (base.regs (FusedPolynomialProducer.tag 297))
    (base.regs (FusedPolynomialProducer.present 297)) (base.regs (FusedPolynomialProducer.found 297))
  rw [RecordPrograms.state_eq_self (FusedPolynomialProducer.outer 297 239) base
    (base.regs (FusedPolynomialProducer.tag 297))
    (base.regs (FusedPolynomialProducer.present 297))
    (base.regs (FusedPolynomialProducer.found 297))
    (encodeRecords (j.factors.map (ClusterFactor.payload k p))++[]) []
    rfl rfl rfl (by simpa using hsrc) hpay] at hz'
  have hlen : (b.stacks outputPort).length = (word (scalar (2*k) 1)).length :=
    congrArg List.length hr.2.1
  exact ⟨t,b,he,ht,hcheck,heq,hcheckpay,hlen.le,⟨u,z,hz',hu,hout.2.1⟩⟩

/-- Explicit measured initialization discharges the generic guarded
assignment fold's former preparation hypothesis. Every supplied
assignment is checked and immediately consumed by the same sum. -/
theorem placed_sum_eval (g k n d H D F B : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (jobs : List Job) (hsize : ∀ j ∈ jobs, j.factors.length ≤ F)
    (hj : ∀ j ∈ jobs, ∀ l ∈ j.factors, ClusterFactor.admittedJob
      (prepare (place g k n (f.map (List.map Prod.fst))) d f) n k D l)
    (hm : jobs.length*2^(((4*k+2)*D+1)*F) ≤ 2^B)
    (a : FusedPolynomialProducer.Data 394 310)
    (hr : FusedPolynomialProducer.invariant (2*k) a [])
    (suffix : List Bool) (v pr found : Bool) :=
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  GuardedAssignment.sum_eval initializeCommand inputPort (2*k) (F*D) (((4*k+2)*D+1)*F) B
    jobs (jobPayload k p) Job.equations (jobProduct k p)
    (prepCost k p) (productCost k H D p) (fun _ => (word (scalar (2*k) 1)).length)
    (fun j hja base hs hz => prepared_job_eval g k n d H D f hg hcolor hv j (hj j hja) base hs hz)
    (fun j hja => by
      let A := (4*k+2)*D+1
      let fs := j.factors.map (ClusterFactor.value k p)
      have hf : ∀ q ∈ fs, KeysWithin (BoundedKey (2*k) D) q ∧ coefficientMass q ≤ 2^A := by
        intro q hq
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
        have h := ClusterFactor.placed_job_eval g k n d H D f hg hcolor hv l (hj j hja l hl)
        exact ⟨h.1,h.2.2.1⟩
      have hk := product_support (2*k) D fs (fun q hq => (hf q hq).1)
      have hlen : fs.length ≤ F := by simpa [fs] using hsize j hja
      have hmass : coefficientMass (product (2*k) fs) ≤ 2^(A*fs.length) := by
        apply (coefficientMass_product (2*k) fs).trans
        simpa only [Nat.pow_mul] using
          (prod_le_pow fs coefficientMass (2^A) (fun q hq => (hf q hq).2))
      refine ⟨?_,product_keys_nodup (2*k) fs,hmass.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left A hlen))⟩
      intro e he
      have h := hk e he
      exact ⟨h.1,fun x hx => (h.2 x hx).trans (Nat.mul_le_mul_right D hlen)⟩)
    hm a hr suffix v pr found

#print axioms prepared_job_eval
#print axioms placed_sum_eval

#print axioms initialize_eval
end GIR.Complexity.AssignmentPacket
