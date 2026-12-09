import GIR.Complexity.Machine.PolynomialAffine
import GIR.Complexity.Machine.MachineComposition
import GIR.Complexity.Machine.LiteralProducer
import GIR.Complexity.Polynomial.ClauseStructuralCost

/-! Final clause assembly. The product accumulator is directly aliased
with the affine input archive, and the unary width is shared. All other
affine scratch ports and controls are private. Each literal is produced
and multiplied during one traversal of the ordered input packets. -/
namespace GIR.Complexity.ClauseAssembly
open GIR.Algebra GIR.Geography GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open PolynomialAssembly.Fold (word)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

abbrev Data := StructuredProgram.State 297 239
abbrev Code := Cmd 297 239
def productRegs : Fin 225 → Fin 297 := Fin.castAdd 72
def productStacks : Fin 184 → Fin 239 := Fin.castAdd 55
def affineAliases (i : Fin 55) : Option (Fin 184) :=
  if i = 49 then some (RetrievalAssembly.assemblyStacks 0)
  else if i = 52 then some (RetrievalAssembly.assemblyStacks 52) else none
def affineRegs : Fin 72 → Fin 297 := MachineComposition.registers
def affineStacks : Fin 55 → Fin 239 := MachineComposition.stackMap affineAliases
theorem productRegs_inj : Function.Injective productRegs := Fin.castAdd_injective 225 72
theorem productStacks_inj : Function.Injective productStacks := Fin.castAdd_injective 184 55
theorem affineRegs_inj : Function.Injective affineRegs := MachineComposition.registers_inj
theorem affineStacks_inj : Function.Injective affineStacks := by
  apply MachineComposition.stackMap_inj
  intro i j k hi hj
  have hd : RetrievalAssembly.assemblyStacks 0 ≠ RetrievalAssembly.assemblyStacks 52 :=
    fun h => (by decide : (0 : Fin 58) ≠ 52) (RetrievalAssembly.assemblyStacks_inj h)
  by_cases h : i = 49 <;> by_cases h' : j = 49 <;>
    by_cases h2 : i = 52 <;> by_cases h2' : j = 52 <;> simp_all [affineAliases]

def productView (a : Data) := projectState productRegs productStacks a
def affineView (a : Data) := projectState affineRegs affineStacks a
def multiplyFactors : Code := liftCommand (RetrievalAssembly.commandWith LiteralProducer.command true)
  123 (RetrievalAssembly.assemblyStacks 0) productRegs productStacks
def finalize : Code := liftCommand PolynomialAssembly.affine 49 0 affineRegs affineStacks
def command : Code := .seq multiplyFactors finalize

/-- Exact execution from prepared literal packets, with no intermediate
factor collector. The selected flag still comes from the prepared
clause header; generating that header is an upstream obligation. -/
theorem command_eval (g k n d H : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (jobs : List LiteralProducer.Job)
    (hjobs : ∀ j ∈ jobs, RetrievalFactorStream.admittedJob
      (prepare (place g k n (f.map (List.map Prod.fst))) d f) n k (LiteralProducer.localJob j))
    (a : Data)
    (hready : RetrievalAssembly.invariant (2*k) (productView a) (scalar (2*k) 1))
    (hsrc : let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
      (productView a).stacks 123 = encodeRecords (jobs.map (LiteralProducer.jobPayload k p)))
    (hpayload : (productView a).stacks 124 = [])
    (hc : (affineView a).regs 70 = !(jobs.any LiteralProducer.Job.selected))
    (hs : (affineView a).regs 71 = true)
    (hclean : ∀ i : Fin 55, i ≠ 49 → i ≠ 52 → (affineView a).stacks i = []) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    let W := 2*k
    let A := 4*k+2
    let factors := jobs.map (LiteralProducer.jobValue k p)
    let G := jobs.length
    let B := A*jobs.length
    let U := PolynomialAssembly.Fold.uniformVisit true
      (BatchVolumeArithmetic.upperExponent G) W B G 1 B
      ((G+1)^W) (2^W) (PolynomialAssembly.Fold.archiveBound W G B)
      (PolynomialAssembly.Fold.archiveBound W 1 A)
    ∃ t b, Eval command t a b ∧
      t ≤ 5+MeasuredPolynomialFold.budget (LiteralProducer.jobPayload k p)
        (fun j => RetrievalAssembly.visitAllowance (LiteralProducer.jobPayload k p j)
          (LiteralProducer.jobValue k p j) (LiteralProducer.jobCost k H p j) U) jobs+
        PolynomialAssembly.constantAllowance W (!(jobs.any LiteralProducer.Job.selected))+6+
        SignedAccumulationRuntime.allowance W G (B+1) (product W factors).length ∧
      (affineView b).stacks 0 =
        word (PolynomialAssembly.clauseValue W (jobs.any LiteralProducer.Job.selected) factors) ∧
      KeysWithin (BoundedKey W G) (PolynomialAssembly.clauseValue W (jobs.any LiteralProducer.Job.selected) factors) ∧
      (keys (PolynomialAssembly.clauseValue W (jobs.any LiteralProducer.Job.selected) factors)).Nodup ∧
      coefficientMass (PolynomialAssembly.clauseValue W (jobs.any LiteralProducer.Job.selected) factors) ≤ 2^(B+1) := by
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  let W := 2*k
  let A := 4*k+2
  let factors := jobs.map (LiteralProducer.jobValue k p)
  let G := jobs.length
  let B := A*jobs.length
  let selected := jobs.any LiteralProducer.Job.selected
  let base := productView a
  have hf : ∀ q ∈ factors, KeysWithin (BoundedKey W 1) q ∧
      (keys q).Nodup ∧ coefficientMass q ≤ 2^A := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    have h := LiteralProducer.placed_job_eval g k n d H f hg hcolor hv j (hjobs j hj)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨t,z,he,hn,hout,_,_⟩ :=
    LiteralProducer.placed_product_eval g k n d H f hg hcolor hv jobs hjobs
      base hready [] (base.regs 145) (base.regs 146) (base.regs 147)
  have hself := RecordPrograms.state_eq_self RetrievalAssembly.outer base
    (base.regs 145) (base.regs 146) (base.regs 147)
    (encodeRecords (jobs.map (LiteralProducer.jobPayload k p))++[]) []
    rfl rfl rfl (by simpa using hsrc) hpayload
  rw [hself] at he
  let c := embedState productRegs productStacks a z
  have hframe (i : Fin 55) (h49 : i ≠ 49) (h52 : i ≠ 52) :
      (affineView c).stacks i = (affineView a).stacks i :=
    MachineComposition.stack_frame productRegs productStacks affineRegs affineStacks a z i
      (MachineComposition.stackMap_frame affineAliases i (by simp [affineAliases,h49,h52]))
  have hreg (i : Fin 72) : (affineView c).regs i = (affineView a).regs i :=
    MachineComposition.register_frame productRegs productStacks affineRegs affineStacks a z i
      (MachineComposition.registers_frame i)
  have hinput : (affineView c).stacks 49 = word (product W factors) := by
    change (projectState affineRegs affineStacks (embedState productRegs productStacks a z)).stacks 49 = _
    rw [MachineComposition.stack_shared productRegs productStacks affineRegs affineStacks
      a z productStacks_inj 49 (RetrievalAssembly.assemblyStacks 0) (by decide)]
    exact hout.2.1
  have hwidth : (affineView c).stacks 52 = List.replicate W true :=
    (MachineComposition.stack_shared productRegs productStacks affineRegs affineStacks
      a z productStacks_inj 52 (RetrievalAssembly.assemblyStacks 52) (by decide)).trans hout.2.2.1
  have hq : KeysWithin (BoundedKey W G) (product W factors) := by
    simpa [G,factors] using (product_support W 1 factors (fun p hp => (hf p hp).1))
  have hm : coefficientMass (product W factors) ≤ 2^B := by
    apply (coefficientMass_product W factors).trans
    simpa only [B,factors,List.length_map,Nat.pow_mul] using
      (prod_le_pow factors coefficientMass (2^A) (fun p hp => (hf p hp).2.2))
  have hmass : coefficientMass (scalar W (PolynomialAssembly.constantBit (!selected)))+
      coefficientMass (product W factors) ≤ 2^(B+1) := by
    rw [coefficientMass_scalar,Nat.pow_succ]
    have hp : 0 < (2:Nat)^B := by positivity
    cases selected <;> simp [PolynomialAssembly.constantBit] <;> omega
  obtain ⟨m,d,hd,hmd,hout',_⟩ :=
    PolynomialAssembly.clauseFinalize_eval W G (B+1) selected factors (affineView c)
      hwidth ((hreg 70).trans hc) ((hreg 71).trans hs) hinput
      (fun i h49 h52 => (hframe i h49 h52).trans (hclean i h49 h52)) hq hmass
  obtain ⟨hrun,hview⟩ := MachineComposition.seq_eval
    (RetrievalAssembly.commandWith LiteralProducer.command true) PolynomialAssembly.affine
    123 (RetrievalAssembly.assemblyStacks 0) 49 0
    productRegs productStacks affineRegs affineStacks
    productRegs_inj productStacks_inj affineRegs_inj affineStacks_inj
    a z d t m he hd
  have hadm := PolynomialAssembly.Fold.clause_output_admission W 1 A selected factors
    (fun q hq => ⟨(hf q hq).1,(hf q hq).2.2⟩)
  refine ⟨_,_,hrun,by omega,?_,?_⟩
  · change (projectState affineRegs affineStacks _).stacks 0 = _
    rw [hview]
    simpa only [word,InsertionRecordIterator.records,MeasuredPolynomialFold.encodeTerm,
      List.map_map,Function.comp_def] using hout'
  · simpa only [List.length_map,Nat.mul_one,G,B,factors] using hadm

/-- The mathematical factor list and selection flag use the existing
prepared clause receipt, with no independent clause algebra. -/
def clauseFactors (p : Prepared) (eta : Hints) (axis row : Nat)
    (selected : List (Incidence × Bool)) (x : Nat → Bool) : List Poly :=
  ((selected.filter fun z => z.1.edge.1 == row).map
    fun z => (literalFactorReceipt p eta axis x z).1)

def clauseSelected (row : Nat) (selected : List (Incidence × Bool)) : Bool :=
  (selected.filter fun z => z.1.edge.1 == row).any Prod.snd

theorem clauseValue_exact (p : Prepared) (eta : Hints) (axis row : Nat)
    (selected : List (Incidence × Bool)) (x : Nat → Bool) :
    PolynomialAssembly.clauseValue (2*p.placement.k) (clauseSelected row selected)
      (clauseFactors p eta axis row selected x) =
      schemeClausePart (preparedView p) eta axis row selected x := by
  rw [← preparedClauseReceipt_value p eta axis row selected x]
  unfold PolynomialAssembly.clauseValue clauseSelected clauseFactors preparedClauseReceipt
  dsimp only
  simp only [filterReceipt_exact,List.map_map,Function.comp_def,physicalProductReceipt_value,
    addReceipt_value]
  split <;> rfl

#print axioms command_eval
#print axioms clauseValue_exact
end GIR.Complexity.ClauseAssembly
