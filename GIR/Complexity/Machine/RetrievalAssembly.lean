import GIR.Complexity.Machine.RetrievalFactorStream
import GIR.Complexity.Machine.FusedPolynomialProducer

/-! Geographic retrieval is a specialization of the arbitrary-dimension
fused producer. The original API names retain their fixed packet ports. -/
namespace GIR.Complexity.RetrievalAssembly
open GIR.Algebra GIR.Geography GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open PolynomialAssembly.Fold (word ready step admitted visitCost)

abbrev Data := FusedPolynomialProducer.Data 142 123
abbrev Code := FusedPolynomialProducer.Code 142 123
abbrev streamRegs := FusedPolynomialProducer.streamRegs 142
abbrev streamStacks := FusedPolynomialProducer.streamStacks 123
abbrev assemblyRegs := FusedPolynomialProducer.assemblyRegs 142
abbrev assemblyStacks := FusedPolynomialProducer.assemblyStacks 123
abbrev streamRegs_inj := FusedPolynomialProducer.streamRegs_inj 142
abbrev streamStacks_inj := FusedPolynomialProducer.streamStacks_inj 123
abbrev assemblyRegs_inj := FusedPolynomialProducer.assemblyRegs_inj 142
abbrev assemblyStacks_inj := FusedPolynomialProducer.assemblyStacks_inj 123
abbrev streamView := @FusedPolynomialProducer.streamView 142 123
abbrev assemblyView := @FusedPolynomialProducer.assemblyView 142 123
abbrev outer := FusedPolynomialProducer.outer 142 123
abbrev produceWith (kernel : RetrievalFactorProducer.Code) :=
  FusedPolynomialProducer.produceWith kernel 81 0
abbrev callbackWith (kernel : RetrievalFactorProducer.Code) :=
  FusedPolynomialProducer.callbackWith kernel 81 0
abbrev commandWith (kernel : RetrievalFactorProducer.Code) :=
  FusedPolynomialProducer.commandWith kernel 81 0
abbrev command := commandWith RetrievalFactorProducer.packetCommand
abbrev invariant := @FusedPolynomialProducer.invariant 142 123
abbrev visitAllowance := FusedPolynomialProducer.visitAllowance 123
abbrev fold_eval {Job : Type} (kernel : RetrievalFactorProducer.Code) :=
  @FusedPolynomialProducer.fold_eval 142 123 Job kernel 81 0
abbrev product_eval {Job : Type} (kernel : RetrievalFactorProducer.Code) :=
  @FusedPolynomialProducer.product_eval 142 123 Job kernel 81 0
abbrev sum_eval {Job : Type} (kernel : RetrievalFactorProducer.Code) :=
  @FusedPolynomialProducer.sum_eval 142 123 Job kernel 81 0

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



#print axioms placed_eval
end GIR.Complexity.RetrievalAssembly
