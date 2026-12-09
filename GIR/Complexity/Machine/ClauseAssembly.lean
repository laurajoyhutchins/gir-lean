import GIR.Complexity.Machine.PolynomialAffine
import GIR.Complexity.Machine.PolynomialAssemblyAdmission
import GIR.Complexity.Polynomial.ClauseStructuralCost

/-! Final clause assembly. The product accumulator is directly aliased
with the affine input archive, and the unary width is shared. All other
affine scratch ports and controls are private. The clause factor collector
must have been produced in the original incidence order. -/
namespace GIR.Complexity.ClauseAssembly
open GIR.Algebra GIR.Geography GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open PolynomialAssembly.Fold (word collectorView ready step collectorCommand)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

abbrev Data := StructuredProgram.State 152 115
abbrev Code := Cmd 152 115
def productRegs : Fin 80 → Fin 152 := Fin.castAdd 72
def productStacks : Fin 60 → Fin 115 := Fin.castAdd 55
def affineRegs (i : Fin 72) : Fin 152 := ⟨80+i.val,by omega⟩
def affineStacks (i : Fin 55) : Fin 115 :=
  if i = 49 then 0 else if i = 52 then 52 else ⟨60+i.val,by omega⟩
theorem productRegs_inj : Function.Injective productRegs := Fin.castAdd_injective 80 72
theorem productStacks_inj : Function.Injective productStacks := Fin.castAdd_injective 60 55
theorem affineRegs_inj : Function.Injective affineRegs := by
  intro i j h
  apply Fin.ext
  have hv := congrArg (fun x : Fin 152 => x.val) h
  change 80+i.val = 80+j.val at hv
  omega
theorem affineStacks_inj : Function.Injective affineStacks := by
  intro i j h
  apply Fin.ext
  have hv := congrArg (fun x : Fin 115 => x.val) h
  by_cases hi : i = 49 <;> by_cases hj : j = 49 <;>
    by_cases hi' : i = 52 <;> by_cases hj' : j = 52 <;>
    simp_all [affineStacks] <;> omega

def productView (a : Data) := projectState productRegs productStacks a
def affineView (a : Data) := projectState affineRegs affineStacks a
def multiplyFactors : Code := liftCommand (collectorCommand true) 58 0 productRegs productStacks
def finalize : Code := liftCommand PolynomialAssembly.affine 49 0 affineRegs affineStacks
def command : Code := .seq multiplyFactors finalize

/-- No host-side product is substituted between the commands. The only
product archive given at entry is the reverse list of actual literal
factors, and the affine source is the physical output of multiplication. -/
theorem command_eval (W D A : Nat) (selected : Bool) (factors : List Poly)
    (hf : ∀ p ∈ factors, KeysWithin (BoundedKey W D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^A)
    (a : Data)
    (hready : ready W (collectorView (productView a)) (scalar W 1))
    (hrev : (productView a).stacks 58 = encodeRecords (factors.map word).reverse)
    (h55 : (productView a).stacks 55 = encodeRecords [])
    (h56 : (productView a).stacks 56 = []) (h59 : (productView a).stacks 59 = [])
    (hc : (affineView a).regs 70 = !selected)
    (hs : (affineView a).regs 71 = true)
    (hclean : ∀ i : Fin 55, i ≠ 49 → i ≠ 52 → (affineView a).stacks i = []) :
    let G := factors.length*D
    let B := A*factors.length
    let H := BatchVolumeArithmetic.upperExponent G
    let U := PolynomialAssembly.Fold.uniformVisit true H W B G D B
      ((G+1)^W) ((D+1)^W) (PolynomialAssembly.Fold.archiveBound W G B)
      (PolynomialAssembly.Fold.archiveBound W D A)
    ∃ t b, Eval command t a b ∧
      t ≤ 10*(encodeRecords (factors.map word)).length+7+
        MeasuredPolynomialFold.budget word (fun _ => U) factors+
        PolynomialAssembly.constantAllowance W (!selected)+6+
        SignedAccumulationRuntime.allowance W G (B+1) (product W factors).length ∧
      (affineView b).stacks 0 = word (PolynomialAssembly.clauseValue W selected factors) := by
  let G := factors.length*D
  let B := A*factors.length
  let H := BatchVolumeArithmetic.upperExponent G
  let U := PolynomialAssembly.Fold.uniformVisit true H W B G D B
    ((G+1)^W) ((D+1)^W) (PolynomialAssembly.Fold.archiveBound W G B)
    (PolynomialAssembly.Fold.archiveBound W D A)
  obtain ⟨n,z,he,hn,hout,hw,_⟩ :=
    PolynomialAssembly.Fold.collectorCommand_eval true H W B G D B factors (scalar W 1)
      (fun _ => U) (fun pre q rest h =>
        PolynomialAssembly.Fold.product_prefix_uniform W D A factors hf pre q rest h)
      (productView a) hready hrev h55 h56 h59
  let c := embedState productRegs productStacks a z
  have hrun : Eval multiplyFactors (n+1) a c :=
    eval_liftCommand_from_state (collectorCommand true) 58 0
      productRegs productStacks a productRegs_inj productStacks_inj he
  have hframe (i : Fin 55) (h49 : i ≠ 49) (h52 : i ≠ 52) :
      (affineView c).stacks i = (affineView a).stacks i := by
    change c.stacks (affineStacks i) = a.stacks (affineStacks i)
    apply embedState_stack_frame productRegs productStacks a z (affineStacks i)
    rintro ⟨j,hj⟩
    have hv := congrArg (fun x : Fin 115 => x.val) hj
    have hj' := j.isLt
    simp [productStacks,affineStacks,h49,h52] at hv
    omega
  have hreg (i : Fin 72) : (affineView c).regs i = (affineView a).regs i := by
    change c.regs (affineRegs i) = a.regs (affineRegs i)
    apply embedState_register_frame productRegs productStacks a z (affineRegs i)
    rintro ⟨j,hj⟩
    have hv := congrArg (fun x : Fin 152 => x.val) hj
    have hj' := j.isLt
    change j.val = 80+i.val at hv
    omega
  have hinput : (affineView c).stacks 49 = word (product W factors) := by
    change c.stacks (productStacks 0) = _
    rw [embedState_stack productRegs productStacks a z productStacks_inj 0]
    simpa [step,product] using hout
  have hwidth : (affineView c).stacks 52 = List.replicate W true := by
    change c.stacks (productStacks 52) = _
    exact (embedState_stack productRegs productStacks a z productStacks_inj 52).trans hw
  have hq := product_support W D factors (fun p hp => (hf p hp).1)
  have hm : coefficientMass (product W factors) ≤ 2^B := by
    apply (coefficientMass_product W factors).trans
    simpa only [B,Nat.pow_mul] using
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
  let b := embedState affineRegs affineStacks c d
  have hb : Eval finalize (m+1) c b :=
    eval_liftCommand_from_state PolynomialAssembly.affine 49 0
      affineRegs affineStacks c affineRegs_inj affineStacks_inj hd
  refine ⟨_,b,hrun.seq hb,by omega,?_⟩
  exact (embedState_stack affineRegs affineStacks c d affineStacks_inj 0).trans
    (by simpa only [word,InsertionRecordIterator.records,MeasuredPolynomialFold.encodeTerm,
      List.map_map,Function.comp_def] using hout')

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
