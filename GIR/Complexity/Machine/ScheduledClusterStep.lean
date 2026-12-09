import GIR.Complexity.Machine.ClusterAssignmentAdmission

/-! Concrete scheduled cluster callback. The factor fold is fixed,
and all polynomial arithmetic and routing charges are bounded by the
same scheduled producer dimension. Only the physical factor-list
preparation, controller and reset boundary remain. -/
namespace GIR.Complexity.ScheduledClusterStep
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding BatchVolumeArithmetic
open Mathematical.ProducerResources PrefixPolynomialStorage CoarseSimulation
open PreparedBatchProduction ClusterAssignmentAdmission
open ClusterProductRouting (Data Code accView prodView)

def command : Code := ClusterProductRouting.command FactorListFold.command

def allowance (M : Nat) : Nat :=
  FactorListFold.foldBudget M+6*FactorListFold.archiveAllowance M+8+
    SignedClusterHandoff.resourceAllowance M

/-- Discharge every numerical premise of the actual signed row allowance
from the four independent polynomial dimensions. -/
theorem signed_budget (W D B Q M : Nat)
    (hw : W ≤ M) (hh : upperExponent D ≤ M) (hb : B ≤ M)
    (hs : (D+1)^W ≤ M) (hq : Q ≤ (D+1)^W) :
    SignedClusterHandoff.allowance W D B (FactorListFold.archiveAllowance M) Q ≤
      SignedClusterHandoff.resourceAllowance M := by
  let H := upperExponent D
  let L := TermProductPreparation.inputWidth H W B
  let K := 1+(2*(H+2)+2)*W
  let S := (D+1)^W
  let X := 30*(M+1)^2
  have hd := prefix_dimension_arithmetic H W B S M hh hw hb hs
  change H+W+B+L+K+S+2 ≤ X at hd
  have hL : termPayload W (H+1) (B+1) = L := by
    unfold L termPayload coordinateFrame TermProductPreparation.inputWidth
    ring
  have ht := pair_allowance_le H W B B L K S X
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hWX : W ≤ X := by omega
  have hLX : L ≤ X := by omega
  have hQX : Q ≤ X := by omega
  apply SignedClusterHandoff.allowance_le W D B (FactorListFold.archiveAllowance M) Q M
    hWX hLX hQX (FactorListFold.archiveAllowance_polynomial M)
  rw [hL]
  exact ht

/-- The next actual accepted assignment, with its factor list already
physically serialized by the producer controller, executes the existing
factor-list multiplication followed by the charged routing and signed
accumulation. No external product or mass premise remains. -/
theorem accepted_eval (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis color : Nat) (mask : Mask) (pre : List Mask) (bits : Mask)
    (rest : List Mask) (old : Poly) (d : Data) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let x := clusterAssignment s axis color bits
    let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
    let q := product s.width fs
    let p := sumPrefix (emission s (s.unpack eta) (s.unpack gamma) axis color mask)
      pre pre.length
    let M := producerDimension r N f
    assignmentWords s axis color = pre++bits::rest →
    s.localChecks (s.unpack eta) (s.unpack gamma) axis color x = true →
    FactorListFold.relation (prodView d) ([],scalar s.width 1) →
    (prodView d).stacks 52 = encodeRecords (fs.map FactorListFold.encode) →
    MeasuredPolynomialProduct.ready old (SignedAccumulationRuntime.view (accView d)) p →
    ((accView d).stacks 49).length ≤ FactorListFold.archiveAllowance M →
    d.stacks 51 = [] → d.stacks 108 = [] →
    (accView d).regs 71 = false →
    (accView d).stacks 52 = List.replicate s.width true →
    (accView d).stacks 53 = [] → (accView d).stacks 54 = [] →
    (accView d).regs 65 = false → (accView d).regs 66 = true →
    (accView d).regs 67 = false →
    ∃ n e next, Eval command n d e ∧ n ≤ allowance M ∧
      MeasuredPolynomialProduct.ready q next (add p q) ∧
      SignedAccumulationRuntime.view (accView e) =
        RecordPrograms.state PairReplay.outer next false true false [] [] ∧
      (accView e).stacks 52 = (accView d).stacks 52 ∧
      (accView e).stacks 53 = [] ∧ (accView e).stacks 54 = [] ∧
      e.stacks 55 = [] ∧ e.stacks 108 = [] ∧
      ∃ prodEnd, FactorListFold.relation prodEnd
        (fs.foldl FactorListFold.step ([],scalar s.width 1)) ∧
      prodView e = ClusterProductRouting.consumed
        (RecordPrograms.state FactorListFold.ports prodEnd false true false [] []) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  let x := clusterAssignment s axis color bits
  let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
  let q := product s.width fs
  let p := sumPrefix (emission s (s.unpack eta) (s.unpack gamma) axis color mask)
    pre pre.length
  let M := producerDimension r N f
  let G := producerDegree r N f
  let B := colorExponent s (3*universalK (4*r)+1)
  let A := FactorListFold.archiveAllowance M
  intro hsplit hcheck hprod hsource hacc hold h51 h108 hsign hwidth h53 h54 h65 h66 h67
  have hq : emission s (s.unpack eta) (s.unpack gamma) axis color mask bits = some q := by
    change s.localChecks (s.unpack eta) (s.unpack gamma) axis color x = true at hcheck
    change (if s.localChecks (s.unpack eta) (s.unpack gamma) axis color x
      then some q else none) = some q
    exact if_pos hcheck
  obtain ⟨hp,hn,hqk,hqn,hm⟩ :=
    scheduled_next_admission r N f hr hv eta gamma he axis color mask pre bits rest q hsplit hq
  obtain ⟨hw,hh,hb,hs,_,_,_,_,_,hc⟩ := producer_dimensions r N f hr hv
  have hcolors : 1 ≤ s.colors := by
    have hd := scheduled_scheme 1 r r N f (by decide) (by omega) (by omega) hv
    change 1 ≤ s.colors
    rw [show s.colors = r from hd.dimensions.1]
    omega
  have hB : B ≤ M := by
    have h := Nat.mul_le_mul_right B hcolors
    simp only [Nat.one_mul] at h
    exact h.trans (hc.trans hb)
  have hmass : coefficientMass q ≤ 2^B := by
    change coefficientMass p+coefficientMass q ≤ 2^B at hm
    omega
  have harch : (SignedClusterHandoff.encode q).length ≤ A :=
    FactorListFold.archive_le s.width G B G M q hqk hqn hmass (Nat.le_refl _) hw hh hB hs
  obtain ⟨t,next,ht,hprodEnd,hev,hout⟩ :=
    FactorListFold.scheduled_inner_eval r N f hr hv eta he axis color mask x
      (prodView d) hprod ((prodView d).regs 68) ((prodView d).regs 69) ((prodView d).regs 70)
  have hself : RecordPrograms.state FactorListFold.ports (prodView d)
      ((prodView d).regs 68) ((prodView d).regs 69) ((prodView d).regs 70)
      (encodeRecords (fs.map FactorListFold.encode)) [] = prodView d :=
    RecordPrograms.state_eq_self FactorListFold.ports (prodView d) _ _ _ _ []
      rfl rfl rfl hsource hprod.1.2.2.2.1
  change Eval FactorListFold.command t
    (RecordPrograms.state FactorListFold.ports (prodView d)
      ((prodView d).regs 68) ((prodView d).regs 69) ((prodView d).regs 70)
      (encodeRecords (fs.map FactorListFold.encode)) [])
    (RecordPrograms.state FactorListFold.ports next false true false [] []) at hev
  rw [hself] at hev
  have hout' : (RecordPrograms.state FactorListFold.ports next false true false [] []).stacks 0 =
      SignedClusterHandoff.encode q := by
    exact (RecordPrograms.state_stack_frame FactorListFold.ports next false true false [] []
      0 (by decide) (by decide)).trans hout
  obtain ⟨n,e,a,hnrun,hncost,hready,hview,h52',h53',h54',h55',h108',hprodFrame⟩ :=
    ClusterProductRouting.command_eval FactorListFold.command d s.width G B A old p q t
      (RecordPrograms.state FactorListFold.ports next false true false [] [])
      hev hout' h51 h108 hacc hold harch hsign hwidth h53 h54 h65 h66 h67 hp hn hqk hm
  have hqsize := bounded_support_length_le s.width G q hqn hqk
  have hcost := signed_budget s.width G B q.length M hw hh hB hs hqsize
  refine ⟨n,e,a,hnrun,?_,hready,hview,h52',h53',h54',h55',h108',⟨next,hprodEnd,hprodFrame⟩⟩
  change t ≤ FactorListFold.foldBudget M at ht
  change SignedClusterHandoff.allowance s.width G B A q.length ≤
    SignedClusterHandoff.resourceAllowance M at hcost
  change n ≤ t+6*A+8+SignedClusterHandoff.allowance s.width G B A q.length at hncost
  change n ≤ FactorListFold.foldBudget M+6*A+8+SignedClusterHandoff.resourceAllowance M
  exact hncost.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right ht _) _) hcost)

#print axioms signed_budget
#print axioms accepted_eval
end GIR.Complexity.ScheduledClusterStep
