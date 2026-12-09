import GIR.Complexity.Machine.ClusterLifecycleBoundary
import GIR.Complexity.Machine.ScheduledClusterStep

/-! At assignment boundaries the factor producer is reseeded and the
cluster sum survives. Factor generation may fill only the source list
and auxiliary workspace before the fixed accepted command. Rejected
assignments never invoke the multiplication or reset. -/
namespace GIR.Complexity.ClusterLifecycle
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding BatchVolumeArithmetic
open Mathematical.ProducerResources PrefixPolynomialStorage CoarseSimulation
open PreparedBatchProduction ClusterAssignmentAdmission
open ClusterProductRouting (prodView accView)
open ClusterProducerReset (Data Code core coreRegs coreStacks coreRegs_inj coreStacks_inj)

def accepted : Code :=
  .seq (liftCommand ScheduledClusterStep.command 0 0 coreRegs coreStacks)
    ClusterProducerReset.reset

def allowance (M : Nat) : Nat :=
  ScheduledClusterStep.allowance M+9*FactorListFold.archiveAllowance M+12

theorem next_prefix (emit : Mask → Option Poly) (pre : List Mask) (bits : Mask) :
    sumPrefix emit (pre++[bits]) (pre++[bits]).length =
      match emit bits with
      | none => sumPrefix emit pre pre.length
      | some q => add (sumPrefix emit pre pre.length) q := by
  simp only [sumPrefix_all,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rfl

/-- The obsolete right operand is an actual earlier factor or the
empty initial archive. Both it and the once-loaded scalar fit in the
same common archive bound; the reset needs no additional size oracle. -/
theorem reset_archives (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis color : Nat) (mask : Mask) (x : Nat → Bool) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
    let M := producerDimension r N f
    (FactorListFold.encode (fs.foldl FactorListFold.step ([],scalar s.width 1)).1).length ≤
      FactorListFold.archiveAllowance M ∧
    (FactorListFold.encode (scalar s.width 1)).length ≤ FactorListFold.archiveAllowance M := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
  let F := s.predicates.length+s.incidences.length
  let D := s.width*scheduledCap 1 r r N
  let b := factorExponent s (3*universalK (4*r)+1)
  let G := producerDegree r N f
  let M := producerDimension r N f
  obtain ⟨hw,hh,hB,hs,_,_,hd,_,hm,_⟩ := producer_dimensions r N f hr hv
  obtain ⟨hlen,hf⟩ := scheduled_inner_factors r N f hr hv eta he axis color mask x
  have hmul : b*F ≤ M := (by rw [Nat.mul_comm]; exact hm.trans hB)
  refine ⟨?_,?_⟩
  · rcases FactorListFold.fold_first_mem fs ([],scalar s.width 1) with h | h
    · rw [h]
      change 1 ≤ FactorListFold.archiveAllowance M
      unfold FactorListFold.archiveAllowance
      omega
    · obtain ⟨hk,hn,hmass⟩ := hf _ h
      have hpos : 1 ≤ F := by
        exact Nat.le_trans (List.length_pos_of_mem h) hlen
      have hd' : D ≤ G := by
        have hh' := Nat.mul_le_mul_right D hpos
        simp only [Nat.one_mul] at hh'
        exact hh'.trans hd
      have hb' : b ≤ M := by
        have hh' := Nat.mul_le_mul_left b hpos
        simp only [Nat.mul_one] at hh'
        exact hh'.trans hmul
      exact FactorListFold.archive_le s.width D b G M _ hk hn hmass hd' hw hh hb' hs
  · apply FactorListFold.archive_le s.width 0 0 G M
    · exact scalar_support s.width 0 1
    · exact scalar_keys_nodup s.width 1
    · rw [coefficientMass_scalar]; decide
    · omega
    · exact hw
    · exact hh
    · omega
    · exact hs

/-- Actual accepted assignment and measured workspace reseeding, with
the existing scheduled factor list as a physical input. All numerical
reset and accumulation costs follow from the same producer dimension. -/
theorem accepted_eval (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis color : Nat) (mask : Mask) (pre : List Mask) (bits : Mask) (rest : List Mask) (d : Data) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let emit := emission s (s.unpack eta) (s.unpack gamma) axis color mask
    let x := clusterAssignment s axis color bits
    let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
    let M := producerDimension r N f
    assignmentWords s axis color = pre++bits::rest →
    s.localChecks (s.unpack eta) (s.unpack gamma) axis color x = true →
    ready s.width M (sumPrefix emit pre pre.length) d →
    d.stacks 107 = encodeRecords (fs.map FactorListFold.encode) →
    ∃ n e, Eval accepted n d e ∧ n ≤ allowance M ∧
      boundary s.width M (sumPrefix emit (pre++[bits]) (pre++[bits]).length) e := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  let emit := emission s (s.unpack eta) (s.unpack gamma) axis color mask
  let x := clusterAssignment s axis color bits
  let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
  let q := product s.width fs
  let p := sumPrefix emit pre pre.length
  let M := producerDimension r N f
  let G := producerDegree r N f
  let B := colorExponent s (3*universalK (4*r)+1)
  let A := FactorListFold.archiveAllowance M
  intro hsplit hcheck hready hsource
  rcases hready with ⟨hprod,⟨old,hacc,hold⟩,h51,h108,hwidth,h53,h54,h65,h66,h67,hsign,hunit⟩
  obtain ⟨t,out,next,ht,htcost,hnext,hview,h52',h53',h54',h55',h108',
    prodEnd,hprodEnd,hprodFrame⟩ :=
    ScheduledClusterStep.accepted_eval r N f hr hv eta gamma he axis color mask
      pre bits rest old (core d) hsplit hcheck hprod hsource hacc hold
      h51 h108 hsign hwidth h53 h54 h65 h66 h67
  obtain ⟨harch,hscalar⟩ := reset_archives r N f hr hv eta he axis color mask x
  have hq : emit bits = some q := by
    change s.localChecks (s.unpack eta) (s.unpack gamma) axis color x = true at hcheck
    change (if s.localChecks (s.unpack eta) (s.unpack gamma) axis color x
      then some q else none) = some q
    exact if_pos hcheck
  obtain ⟨_,_,hqk,hqn,hmass⟩ :=
    scheduled_next_admission r N f hr hv eta gamma he axis color mask pre bits rest q hsplit hq
  obtain ⟨hw,hh,hB,hs,_,_,_,_,_,hc⟩ := producer_dimensions r N f hr hv
  have hcolors : 1 ≤ s.colors := by
    have hd := scheduled_scheme 1 r r N f (by decide) (by omega) (by omega) hv
    rw [show s.colors = r from hd.dimensions.1]
    omega
  have hb : B ≤ M := by
    have hh' := Nat.mul_le_mul_right B hcolors
    simp only [Nat.one_mul] at hh'
    exact hh'.trans (hc.trans hB)
  have hqm : coefficientMass q ≤ 2^B := by
    change coefficientMass p+coefficientMass q ≤ 2^B at hmass
    omega
  have hqarch : (FactorListFold.encode q).length ≤ A :=
    FactorListFold.archive_le s.width G B G M q hqk hqn hqm (Nat.le_refl _) hw hh hb hs
  obtain ⟨n,e,he,hn,hboundary⟩ :=
    finish_eval ScheduledClusterStep.command s.width M p q
      (fs.foldl FactorListFold.step ([],scalar s.width 1)).1
      (fs.foldl FactorListFold.step ([],scalar s.width 1)).2
      d out next prodEnd t ht hnext hview h52' h53' h54' h55' h108'
      hprodEnd hprodFrame hwidth hunit harch hscalar hqarch
  refine ⟨n,e,he,?_,?_⟩
  · change n ≤ t+9*A+12 at hn
    change t ≤ ScheduledClusterStep.allowance M at htcost
    change n ≤ ScheduledClusterStep.allowance M+9*A+12
    omega
  · change boundary s.width M (sumPrefix emit (pre++[bits]) (pre++[bits]).length) e
    rw [next_prefix,hq]
    exact hboundary

/-- The reset does not increase the fixed polynomial degree of the
complete factor fold. The constant is deliberately loose. -/
theorem allowance_polynomial (M : Nat) :
    allowance M ≤ (17025+30000*31^5+15000+20+8000+11000*31^4)*(M+3)^11 := by
  let Z := M+3
  have hz : 0 < Z := by dsimp [Z]; omega
  have hf := FactorListFold.foldBudget_polynomial M
  change FactorListFold.foldBudget M ≤ (17025+30000*31^5)*Z^11 at hf
  have ha := FactorListFold.archiveAllowance_polynomial M
  have h5 : Z^5 ≤ Z^11 := Nat.pow_le_pow_right hz (by decide)
  have h8 : Z^8 ≤ Z^11 := Nat.pow_le_pow_right hz (by decide)
  have h1 : 1 ≤ Z^11 := Nat.one_le_pow _ _ hz
  have ha' : FactorListFold.archiveAllowance M ≤ 1000*Z^11 :=
    ha.trans (Nat.mul_le_mul_left 1000 h5)
  have hs : SignedClusterHandoff.resourceAllowance M ≤ (8000+11000*31^4)*Z^11 :=
    Nat.mul_le_mul_left _ h8
  unfold allowance ScheduledClusterStep.allowance
  change _ ≤ (17025+30000*31^5+15000+20+8000+11000*31^4)*Z^11
  omega

#print axioms allowance_polynomial

#print axioms next_prefix
#print axioms reset_archives
#print axioms accepted_eval
end GIR.Complexity.ClusterLifecycle
