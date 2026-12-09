import GIR.Complexity.Machine.RetrievalFactorStream
import GIR.Complexity.Machine.PolynomialAssemblyAdmission

/-! A fixed linked retrieval/assembly pipeline. The retrieval stream's
reverse collector is exactly the assembly machine's input port. The
two workspaces and all control registers are otherwise disjoint. The
caller supplies prepared input and an initial accumulator, not the
intermediate polynomial archive. -/
namespace GIR.Complexity.RetrievalAssembly
open GIR.Algebra GIR.Geography GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open PolynomialAssembly.Fold (CollectorData collectorView ready word step admitted visitCost collectorCommand)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Data := StructuredProgram.State 228 185
abbrev Code := Cmd 228 185
def streamRegs : Fin 148 → Fin 228 := Fin.castAdd 80
def streamStacks : Fin 126 → Fin 185 := Fin.castAdd 59
def assemblyRegs (i : Fin 80) : Fin 228 := ⟨148+i.val,by omega⟩
def assemblyStacks (i : Fin 60) : Fin 185 :=
  if h : i.val = 58 then 125 else
  if h' : i.val = 59 then 184 else ⟨126+i.val,by have := i.isLt; omega⟩
theorem streamRegs_inj : Function.Injective streamRegs := Fin.castAdd_injective 148 80
theorem streamStacks_inj : Function.Injective streamStacks := Fin.castAdd_injective 126 59
theorem assemblyRegs_inj : Function.Injective assemblyRegs := by
  intro i j h
  apply Fin.ext
  have hh := congrArg (fun x : Fin 228 => x.val) h
  change 148+i.val = 148+j.val at hh
  omega
theorem assemblyStacks_inj : Function.Injective assemblyStacks := by
  intro i j h
  apply Fin.ext
  have hh := congrArg (fun x : Fin 185 => x.val) h
  have hi := i.isLt
  have hj := j.isLt
  unfold assemblyStacks at hh
  repeat' first | split at hh
  all_goals simp_all <;> omega

theorem sharedPort : assemblyStacks 58 = streamStacks 125 := by decide

theorem disjointStack (i : Fin 60) (hi : i ≠ 58) (j : Fin 126) :
    assemblyStacks i ≠ streamStacks j := by
  intro h
  have hh := congrArg (fun x : Fin 185 => x.val) h
  have hj := j.isLt
  have hiv : i.val ≠ 58 := fun h => hi (Fin.ext h)
  unfold assemblyStacks at hh
  simp only [hiv,dif_neg] at hh
  split at hh <;> simp_all <;> omega

def streamView (a : Data) := projectState streamRegs streamStacks a
def assemblyView (a : Data) := projectState assemblyRegs assemblyStacks a
def produce : Code := liftCommand RetrievalFactorStream.command 123 125 streamRegs streamStacks
def assemble (mode : Bool) : Code := liftCommand (collectorCommand mode) 58 0 assemblyRegs assemblyStacks
def command (mode : Bool) : Code := .seq produce (assemble mode)

/-- Generic linked composition, deriving the actual intermediate archive
from the measured stream. The fold relation only sees its own private
workspace, so no framing premise about the producer's result is needed. -/
theorem linked_eval (mode : Bool) (H W C D E B : Nat)
    (items : List Poly) (initial : Poly)
    (T U : Nat) (a : Data) (z : RetrievalFactorStream.Data)
    (t : Nat)
    (hproduce : Eval RetrievalFactorStream.command t (streamView a) z)
    (ht : t ≤ T)
    (hcollector : z.stacks 125 = encodeRecords (items.map word).reverse)
    (hready : ready W (collectorView (assemblyView a)) initial)
    (h55 : (assemblyView a).stacks 55 = encodeRecords [])
    (h56 : (assemblyView a).stacks 56 = [])
    (h59 : (assemblyView a).stacks 59 = [])
    (hadm : ∀ pre q rest, items = pre++q::rest →
      admitted mode H W C D E B (pre.foldl (step mode) initial) q ∧
      visitCost mode H W C D E B (pre.foldl (step mode) initial) q ≤ U) :
    ∃ n b, Eval (command mode) n a b ∧
      n ≤ T+10*(encodeRecords (items.map word)).length+7+
        MeasuredPolynomialFold.budget word (fun _ => U) items ∧
      (assemblyView b).stacks 0 = word (items.foldl (step mode) initial) := by
  let c := embedState streamRegs streamStacks a z
  have hc : Eval produce (t+1) a c :=
    eval_liftCommand_from_state RetrievalFactorStream.command 123 125
      streamRegs streamStacks a streamRegs_inj streamStacks_inj hproduce
  have hframe (i : Fin 60) (hi : i ≠ 58) :
      (assemblyView c).stacks i = (assemblyView a).stacks i := by
    change c.stacks (assemblyStacks i) = a.stacks (assemblyStacks i)
    apply embedState_stack_frame streamRegs streamStacks a z (assemblyStacks i)
    rintro ⟨j,hj⟩
    exact disjointStack i hi j hj.symm
  have hfold (i : Fin 58) :
      (collectorView (assemblyView c)).stacks i =
        (collectorView (assemblyView a)).stacks i := by
    change (assemblyView c).stacks (PolynomialAssembly.Fold.foldStacks i) = _
    apply hframe
    intro h
    have hv := congrArg (fun x : Fin 60 => x.val) h
    have hi := i.isLt
    omega
  have hr : ready W (collectorView (assemblyView c)) initial := by
    exact ⟨(hfold 0).trans hready.1,(hfold 52).trans hready.2.1,
      (hfold 57).trans hready.2.2.1,
      fun i hi => (hfold i).trans (hready.2.2.2 i hi)⟩
  have hrev : (assemblyView c).stacks 58 = encodeRecords (items.map word).reverse := by
    change c.stacks (assemblyStacks 58) = _
    rw [sharedPort,embedState_stack streamRegs streamStacks a z streamStacks_inj 125]
    exact hcollector
  obtain ⟨u,d,hd,hu,hout,_,_⟩ :=
    PolynomialAssembly.Fold.collectorCommand_eval mode H W C D E B items initial
      (fun _ => U) hadm (assemblyView c) hr hrev
      ((hframe 55 (by decide)).trans h55) ((hframe 56 (by decide)).trans h56)
      ((hframe 59 (by decide)).trans h59)
  let b := embedState assemblyRegs assemblyStacks c d
  have hb : Eval (assemble mode) (u+1) c b :=
    eval_liftCommand_from_state (collectorCommand mode) 58 0
      assemblyRegs assemblyStacks c assemblyRegs_inj assemblyStacks_inj hd
  refine ⟨_,b,hc.seq hb,by omega,?_⟩
  exact (embedState_stack assemblyRegs assemblyStacks c d assemblyStacks_inj 0).trans hout

def jobPoly (p : Prepared) (j : RetrievalFactorStream.Job) : Poly :=
  linearPart p (RetrievalFactorStream.jobHints p j) j.axis j.remote j.incidence
    (fun l => j.assignment[l]!)

theorem jobResult_word (p : Prepared) (j : RetrievalFactorStream.Job) :
    RetrievalFactorStream.jobResult p j = word (jobPoly p j) := by
  simp only [RetrievalFactorStream.jobResult,word,jobPoly,
    InsertionRecordIterator.records,MeasuredPolynomialFold.encodeTerm,List.map_map,
    Function.comp_def]

/-- Actual prepared geographic jobs instantiate the linked machine.
No intermediate polynomial list is supplied by the caller. The
remaining assumptions concern only assembly's prefix resources and
the initial prepared packet serialization. -/
theorem placed_eval (mode : Bool) (g k n d J H W C D E B U : Nat)
    (f : GIR.CNF.Formula) (hg : 0 < g) (hcolor : g ≤ 2^J)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (jobs : List RetrievalFactorStream.Job) (initial : Poly)
    (hjobs : ∀ j ∈ jobs,
      RetrievalFactorStream.admittedJob (prepare (place g k n (f.map (List.map Prod.fst))) d f) n k j)
    (a : Data)
    (hclean : RetrievalFactorStream.clean (streamView a))
    (hacc : (streamView a).stacks 125 = encodeRecords [])
    (hsrc : let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
      (streamView a).stacks 123 = encodeRecords (jobs.map (RetrievalFactorStream.jobPayload p)))
    (hpayload : (streamView a).stacks 124 = [])
    (hready : ready W (collectorView (assemblyView a)) initial)
    (h55 : (assemblyView a).stacks 55 = encodeRecords [])
    (h56 : (assemblyView a).stacks 56 = [])
    (h59 : (assemblyView a).stacks 59 = [])
    (hadm : let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
      let items := jobs.map (jobPoly p)
      ∀ pre q rest, items = pre++q::rest →
        admitted mode H W C D E B (pre.foldl (step mode) initial) q ∧
        visitCost mode H W C D E B (pre.foldl (step mode) initial) q ≤ U) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    let items := jobs.map (jobPoly p)
    let T := 3+IndexedRecordTraversal.budget (RetrievalFactorStream.jobPayload p)
      (fun j => RetrievalFactorStream.visitAllowance (RetrievalFactorStream.jobPayload p j)
        (RetrievalFactorStream.jobResult p j) (RetrievalFactorStream.jobCost k J p j)) jobs
    ∃ t b, Eval (command mode) t a b ∧
      t ≤ T+10*(encodeRecords (items.map word)).length+7+
        MeasuredPolynomialFold.budget word (fun _ => U) items ∧
      (assemblyView b).stacks 0 = word (items.foldl (step mode) initial) := by
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  let base := streamView a
  obtain ⟨t,z,he,ht,_,_,_,hout⟩ :=
    RetrievalFactorStream.placed_stream_eval g k n d J f hg hcolor hv jobs hjobs
      base [] hclean hacc (base.regs 145) (base.regs 146) (base.regs 147)
  have hself := RecordPrograms.state_eq_self RetrievalFactorStream.outer base
    (base.regs 145) (base.regs 146) (base.regs 147)
    (encodeRecords (jobs.map (RetrievalFactorStream.jobPayload p))++[]) []
    rfl rfl rfl (by simpa using hsrc) hpayload
  rw [hself] at he
  have hout' : z.stacks 125 = encodeRecords ((jobs.map (jobPoly p)).map word).reverse := by
    simpa only [List.map_map,Function.comp_def,jobResult_word] using hout
  exact linked_eval mode H W C D E B (jobs.map (jobPoly p)) initial
    _ U a z t he ht hout'
    hready h55 h56 h59 hadm

#print axioms linked_eval
#print axioms placed_eval
end GIR.Complexity.RetrievalAssembly
