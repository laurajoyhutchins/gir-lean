import GIR.Complexity.Machine.ClusterFactor
import GIR.Complexity.Machine.LocalChecksMachine
import GIR.Complexity.Polynomial.PreparedClusterProduction

/-! A checked cluster contribution. The local checker is an actual
finite command; its computed bit selects the product or the empty
polynomial. The same outer signed-sum producer handles every assignment,
including rejected assignments, in the original enumeration order. -/
namespace GIR.Complexity.GuardedAssignment
open GIR.Algebra GIR.Counting GIR.Geography GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open PolynomialAssembly.Fold (word)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev ProductData := FusedPolynomialProducer.Data 297 239
abbrev Data := State 394 310
abbrev Code := Cmd 394 310
def productRegs : Fin 380 → Fin 394 := Fin.castAdd 14
def productStacks : Fin 300 → Fin 310 := Fin.castAdd 10
def checkRegs : Fin 14 → Fin 394 := MachineComposition.registers
def checkStacks (i : Fin 10) : Fin 310 := ⟨300+i.val,by omega⟩
theorem productRegs_inj : Function.Injective productRegs := Fin.castAdd_injective 380 14
theorem productStacks_inj : Function.Injective productStacks := Fin.castAdd_injective 300 10
theorem checkRegs_inj : Function.Injective checkRegs := MachineComposition.registers_inj
theorem checkStacks_inj : Function.Injective checkStacks := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 300+i.val = 300+j.val at hv
  omega

def productView (a : Data) : ProductData := projectState productRegs productStacks a
def checkView (a : Data) : LocalChecksMachine.Data := projectState checkRegs checkStacks a
def outputPort : Fin 310 := productStacks (FusedPolynomialProducer.assemblyStacks 239 0)
def decision : Fin 394 := checkRegs 13
def check : Code := liftCommand LocalChecksMachine.command 7 9 checkRegs checkStacks
def readDecision : Code := .base (.atom (.pop (checkStacks 9) decision (checkRegs 12)))
def productCommand : Cmd 380 300 :=
  FusedPolynomialProducer.commandWith ClusterFactor.command ClausePacket.inputPort ClausePacket.outputPort true
def accept : Code := liftCommand productCommand (FusedPolynomialProducer.source 239)
  (FusedPolynomialProducer.assemblyStacks 239 0) productRegs productStacks
def reject : Code := .seq (ProducerFieldLoader.clearMany (checkRegs 11) (checkRegs 12) [outputPort])
  (.base (.atom (.push outputPort decision)))
def command : Code := .seq check (.seq readDecision (.ite decision accept reject))

def value (ok : Bool) (q : Poly) : Poly := if ok then q else []

theorem product_frame (a : Data) (z : LocalChecksMachine.Data) :
    productView (embedState checkRegs checkStacks a z) = productView a := by
  apply congrArg₂ State.mk
  · funext i
    exact MachineComposition.register_frame checkRegs checkStacks productRegs productStacks a z i
      (fun j => (MachineComposition.registers_frame j i).symm)
  · funext i
    apply MachineComposition.stack_frame checkRegs checkStacks productRegs productStacks a z i
    intro j h
    have hv := congrArg Fin.val h
    have hi := i.isLt
    change i.val = 300+j.val at hv
    omega

theorem readDecision_eval (a : Data) (ok : Bool)
    (h : (checkView a).stacks 9 = [ok]) :
    ∃ b, Eval readDecision 1 a b ∧ b.regs decision = ok ∧ productView b = productView a := by
  let b := (StructuredProgram.Atom.pop (checkStacks 9) decision (checkRegs 12)).eval a
  refine ⟨b,.base (.atom _ _),?_,?_⟩
  · change a.stacks (checkStacks 9) = [ok] at h
    simp [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,decision,checkRegs,MachineComposition.registers,h]
  · apply congrArg₂ State.mk
    · funext i
      have hd : productRegs i ≠ decision := (MachineComposition.registers_frame 13 i).symm
      have hp : productRegs i ≠ checkRegs 12 := (MachineComposition.registers_frame 12 i).symm
      change b.regs (productRegs i) = a.regs (productRegs i)
      simp [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,readRegs,hd,hp]
    · funext i
      have hi : productStacks i ≠ checkStacks 9 := by
        intro he; have hv := congrArg Fin.val he; have hil := i.isLt
        change i.val = 309 at hv; omega
      change b.stacks (productStacks i) = a.stacks (productStacks i)
      simp [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,hi]

theorem reject_eval (a : Data) (h : a.regs decision = false) :
    ∃ t b, Eval reject t a b ∧ t ≤ 2*(a.stacks outputPort).length+4 ∧
      b.stacks outputPort = word [] := by
  obtain ⟨t,c,he,ht,hs,hr⟩ := ProducerFieldLoader.clearMany_eval
    (checkRegs 11) (checkRegs 12) [outputPort] a
  have hc : c.stacks outputPort = [] := by
    rw [hs,ProducerFieldLoader.clearManyStacks_apply]
    simp
  have hflag : c.regs decision = false := by
    rw [hr]
    simpa [decision,checkRegs,MachineComposition.registers] using h
  let b := (StructuredProgram.Atom.push outputPort decision).eval c
  have hb : Eval (.base (.atom (.push outputPort decision))) 1 c b := .base (.atom _ _)
  refine ⟨t+1,b,he.seq hb,?_,?_⟩
  · simp at ht; omega
  · simp [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hc,hflag,word,encodeRecords,Encoding.encodeList]

/-- A measured checker, not a host Boolean, controls whether the
product runs. The product's input and output are framed across all
checks. The rejection branch actually writes the canonical empty word. -/
theorem command_eval (es : List LocalHintEquation.Equation) (q : Poly) (T : Nat) (a : Data)
    (hready : LocalChecksMachine.ready (checkView a) true)
    (hsrc : (checkView a).stacks 7 = encodeRecords (es.map LocalHintEquation.payload))
    (hpay : (checkView a).stacks 8 = [])
    (hproduct : ∃ n z, Eval productCommand n (productView a) z ∧ n ≤ T ∧
      z.stacks (FusedPolynomialProducer.assemblyStacks 239 0) = word q) :
    ∃ n b, Eval command n a b ∧
      n ≤ 7+MeasuredPolynomialFold.budget LocalHintEquation.payload LocalChecksMachine.cost es+
        T+2*(a.stacks outputPort).length+4 ∧
      b.stacks outputPort = word (value (es.all LocalHintEquation.holds) q) := by
  let base := checkView a
  obtain ⟨t,z,he,ht,hz,_,_⟩ := LocalChecksMachine.command_eval es base hready []
    (base.regs 11) (base.regs 12) (base.regs 13)
  rw [RecordPrograms.state_eq_self LocalChecksMachine.outer base
    (base.regs 11) (base.regs 12) (base.regs 13)
    (encodeRecords (es.map LocalHintEquation.payload)++[]) []
    rfl rfl rfl (by simpa using hsrc) hpay] at he
  let c := embedState checkRegs checkStacks a z
  have hc := eval_liftCommand_from_state LocalChecksMachine.command 7 9
    checkRegs checkStacks a checkRegs_inj checkStacks_inj he
  have hbit : (checkView c).stacks 9 = [es.all LocalHintEquation.holds] := by
    change c.stacks (checkStacks 9) = _
    exact (embedState_stack checkRegs checkStacks a z checkStacks_inj 9).trans hz.2
  obtain ⟨d,hd,hflag,hframe⟩ := readDecision_eval c (es.all LocalHintEquation.holds) hbit
  have hdprod : productView d = productView a := hframe.trans (product_frame a z)
  cases h : es.all LocalHintEquation.holds
  · have hfalse : d.regs decision = false := hflag.trans h
    obtain ⟨u,b,hb,hu,hout⟩ := reject_eval d hfalse
    have hlen : d.stacks outputPort = a.stacks outputPort :=
      congrArg (fun x : ProductData => x.stacks (FusedPolynomialProducer.assemblyStacks 239 0)) hdprod
    rw [hlen] at hu
    exact ⟨_,b,hc.seq (hd.seq (Eval.ite_false hfalse hb)),by omega,by simpa [value,h] using hout⟩
  · have htrue : d.regs decision = true := hflag.trans h
    obtain ⟨u,y,hy,hu,hout⟩ := hproduct
    rw [← hdprod] at hy
    let b := embedState productRegs productStacks d y
    have hb := eval_liftCommand_from_state productCommand (FusedPolynomialProducer.source 239)
      (FusedPolynomialProducer.assemblyStacks 239 0) productRegs productStacks d
      productRegs_inj productStacks_inj hy
    refine ⟨_,b,hc.seq (hd.seq (Eval.ite_true htrue hb)),by omega,?_⟩
    exact (embedState_stack productRegs productStacks d y productStacks_inj
      (FusedPolynomialProducer.assemblyStacks 239 0)).trans (by simpa [value,h] using hout)

/-- Rejected assignments are zero contributions, not omitted visits.
This is exactly the original cluster summation as a sparse list. -/
def contribution (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) (bits : Mask) : Poly :=
  let x := clusterAssignment s axis color bits
  value (s.localChecks eta gamma axis color x)
    (product s.width (clusterFactors s eta axis color selected x))

theorem contribution_sum_exact (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) :
    ((words (clusterVariableCount s axis color)).map
      (contribution s eta gamma axis color selected)).foldl add [] =
      schemeClusterSum s eta gamma axis color selected := by
  rw [List.foldl_map]
  unfold schemeClusterSum
  unfold clusterVariableCount
  congr 1
  funext a bits
  unfold contribution value clusterAssignment clusterFactors
  split <;> simp_all [add]

/-- Physical fusion of all checked assignments into the cluster sum.
Preparation is an explicit measured execution premise, rather than
an oracle for either the check or the polynomial. The packet initializer
must establish the checker and product input states. -/
theorem sum_eval {Job : Type} (init : Code) (inputPort : Fin 310)
    (W D A B : Nat) (jobs : List Job) (packet : Job → List Bool)
    (equations : Job → List LocalHintEquation.Equation) (factor : Job → Poly)
    (prepCost prodCost rejectLength : Job → Nat)
    (hprepare : ∀ j ∈ jobs, ∀ a : Data, a.stacks inputPort = packet j →
      (∀ i : Fin 310, i ≠ inputPort → a.stacks i = []) →
      ∃ t b, Eval init t a b ∧ t ≤ prepCost j ∧
        LocalChecksMachine.ready (checkView b) true ∧
        (checkView b).stacks 7 = encodeRecords ((equations j).map LocalHintEquation.payload) ∧
        (checkView b).stacks 8 = [] ∧ (b.stacks outputPort).length ≤ rejectLength j ∧
        (∃ u z, Eval productCommand u (productView b) z ∧ u ≤ prodCost j ∧
          z.stacks (FusedPolynomialProducer.assemblyStacks 239 0) = word (factor j)))
    (hf : ∀ j ∈ jobs, KeysWithin (BoundedKey W D) (factor j) ∧
      (keys (factor j)).Nodup ∧ coefficientMass (factor j) ≤ 2^A)
    (hm : jobs.length*2^A ≤ 2^B)
    (a : FusedPolynomialProducer.Data 394 310)
    (hr : FusedPolynomialProducer.invariant W a []) (suffix : List Bool) (v pr found : Bool) :=
  let result := fun j => value ((equations j).all LocalHintEquation.holds) (factor j)
  let cost := fun j => prepCost j+7+MeasuredPolynomialFold.budget LocalHintEquation.payload
    LocalChecksMachine.cost (equations j)+prodCost j+2*rejectLength j+4
  FusedPolynomialProducer.sum_eval (.seq init command) inputPort outputPort W D A B jobs packet
    result cost
    (fun j hj base hs hz => by
      obtain ⟨t,b,he,ht,hready,hsrc,hpay,hlen,hprod⟩ := hprepare j hj base hs hz
      obtain ⟨u,z,hu,huc,hout⟩ := command_eval (equations j) (factor j) (prodCost j)
        b hready hsrc hpay hprod
      exact ⟨t+u,z,he.seq hu,by dsimp [cost]; omega,hout⟩)
    (fun j hj => by
      change KeysWithin (BoundedKey W D) (value _ (factor j)) ∧
        (keys (value _ (factor j))).Nodup ∧ coefficientMass (value _ (factor j)) ≤ 2^A
      cases h : (equations j).all LocalHintEquation.holds
      · simp [value,h,KeysWithin,keys,coefficientMass]
      · simpa [value,h] using hf j hj)
    hm a hr suffix v pr found

#print axioms command_eval
#print axioms contribution_sum_exact
#print axioms sum_eval
end GIR.Complexity.GuardedAssignment
