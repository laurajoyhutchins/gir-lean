import GIR.Complexity.Machine.FactorListAdmission
import GIR.Complexity.Mathematical.ProducerResources

/-! Instantiate the fixed physical factor loop with the actual scheduled
inner and outer factor lists. Their serialized input and unit accumulator
are explicit boundary conditions. No generation of those words is assumed
to be an instruction of the machine. -/
namespace GIR.Complexity.FactorListFold
open GIR.Algebra GIR.Counting GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open StructuredCalls ProgramEncoding
open GIR.Complexity.Mathematical.ProducerResources
open CoarseSimulation

def foldBudget (M : Nat) : Nat :=
  3+(6*archiveAllowance M+allowance (archiveAllowance M) (M+1)+7)*M

theorem foldBudget_polynomial (M : Nat) :
    foldBudget M ≤ (17025+30000*31^5)*(M+3)^11 := by
  let Z := M+3
  have hz : 0 < Z := by dsimp [Z]; omega
  have ha := archiveAllowance_polynomial M
  have hp := productResourceAllowance_polynomial (M+1)
  have h5 : Z^5 ≤ Z^10 := Nat.pow_le_pow_right hz (by decide)
  have h10 : 1 ≤ Z^10 := Nat.one_le_pow _ _ hz
  have h11 : 1 ≤ Z^11 := Nat.one_le_pow _ _ hz
  have ha' : archiveAllowance M ≤ 1000*Z^10 :=
    ha.trans (Nat.mul_le_mul_left 1000 h5)
  have hp' : productResourceAllowance (M+1) ≤ (30000*31^5)*Z^10 := by
    apply hp.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [Z]; omega) 10)
  have hstep : 6*archiveAllowance M+allowance (archiveAllowance M) (M+1)+7 ≤
      (17022+30000*31^5)*Z^10 := by
    unfold allowance
    rw [Nat.add_mul]
    omega
  have hprod : (6*archiveAllowance M+allowance (archiveAllowance M) (M+1)+7)*M ≤
      (17022+30000*31^5)*Z^11 := by
    calc
      _ ≤ ((17022+30000*31^5)*Z^10)*Z :=
        Nat.mul_le_mul hstep (by dsimp [Z]; omega)
      _ = _ := by rw [Nat.pow_succ Z 10,Nat.mul_assoc]
  unfold foldBudget
  change _ ≤ (17025+30000*31^5)*Z^11
  simp only [Nat.add_mul] at hprod ⊢
  omega

/-- Actual inner assignment-factor multiplication with a common
scheduled resource bound and no per-prefix resource assumptions. -/
theorem scheduled_inner_eval (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta : List Int) (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis color : Nat) (mask : Mask) (x : Nat → Bool)
    (base : Data) (hbase : relation base ([],scalar (preparedView (scheduledPrepared 1 r r N f)).width 1))
    (v pr flag : Bool) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
    ∃ t next, t ≤ foldBudget (producerDimension r N f) ∧
      relation next (fs.foldl step ([],scalar s.width 1)) ∧
      Eval command t
        (RecordPrograms.state ports base v pr flag (encodeRecords (fs.map encode)) [])
        (RecordPrograms.state ports next false true false [] []) ∧
      next.stacks 0 = encode (product s.width fs) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
  let F := s.predicates.length+s.incidences.length
  let D := s.width*scheduledCap 1 r r N
  let b := factorExponent s (3*universalK (4*r)+1)
  let M := producerDimension r N f
  let G := producerDegree r N f
  obtain ⟨hw,hh,hB,hs,hF,_,hd,_,hm,_⟩ := producer_dimensions r N f hr hv
  obtain ⟨hlen,hf⟩ := scheduled_inner_factors r N f hr hv eta he axis color mask x
  obtain ⟨t,next,ht,hn,heval,hout⟩ :=
    admitted_command_eval s.width D b F G M fs base hbase hlen hf hd
      (calc b*F = F*b := Nat.mul_comm _ _
            _ ≤ scheduledBucketExponent 1 r r N f := hm
            _ ≤ M := hB)
      hw hh hs v pr flag
  exact ⟨t,next,ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hF) 3),
    hn,heval,hout⟩

/-- Actual outer color-factor multiplication, with the same resource
dimension as the inner factors. This is the unfiltered contraction. -/
theorem scheduled_outer_eval (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis : Nat) (mask : Mask)
    (base : Data) (hbase : relation base ([],scalar (preparedView (scheduledPrepared 1 r r N f)).width 1))
    (v pr flag : Bool) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let fs := (List.range s.colors).map fun color =>
      schemeClusterSum s (s.unpack eta) (s.unpack gamma) axis color (s.incidences.zip mask)
    ∃ t next, t ≤ foldBudget (producerDimension r N f) ∧
      relation next (fs.foldl step ([],scalar s.width 1)) ∧
      Eval command t
        (RecordPrograms.state ports base v pr flag (encodeRecords (fs.map encode)) [])
        (RecordPrograms.state ports next false true false [] []) ∧
      next.stacks 0 = encode (product s.width fs) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  let fs := (List.range s.colors).map fun color =>
    schemeClusterSum s (s.unpack eta) (s.unpack gamma) axis color (s.incidences.zip mask)
  let F := s.colors
  let D := (s.predicates.length+s.incidences.length)*(s.width*scheduledCap 1 r r N)
  let b := colorExponent s (3*universalK (4*r)+1)
  let M := producerDimension r N f
  let G := producerDegree r N f
  obtain ⟨hw,hh,hB,hs,_,hF,_,hd,_,hm⟩ := producer_dimensions r N f hr hv
  obtain ⟨hlen,hf⟩ := scheduled_outer_factors r N f hr hv eta gamma he axis mask
  obtain ⟨t,next,ht,hn,heval,hout⟩ :=
    admitted_command_eval s.width D b F G M fs base hbase hlen.le hf hd
      (calc b*F = F*b := Nat.mul_comm _ _
            _ ≤ scheduledBucketExponent 1 r r N f := hm
            _ ≤ M := hB)
      hw hh hs v pr flag
  exact ⟨t,next,ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hF) 3),
    hn,heval,hout⟩

#print axioms foldBudget_polynomial
#print axioms scheduled_inner_eval
#print axioms scheduled_outer_eval
end GIR.Complexity.FactorListFold
