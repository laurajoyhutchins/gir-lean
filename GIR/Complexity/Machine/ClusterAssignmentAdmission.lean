import GIR.Complexity.Machine.ScheduledFactorFold
import GIR.Complexity.Machine.ClusterProductRouting

/-! Bind prefix admission to the actual ordered GIR assignment words
and the real scheduled factor lists. The coefficient reserve includes
the next product before cancellation; rejected assignments add nothing. -/
namespace GIR.Complexity.ClusterAssignmentAdmission
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open Mathematical.ProducerResources PrefixPolynomialStorage CoarseSimulation
open PreparedBatchProduction

def assignmentWords (s : Scheme I H) (axis color : Nat) : List Mask :=
  words ((List.range s.variables.length).filter
    (fun j => (s.variables[j]!)[axis]! == color)).length

def emission (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (mask : Mask) (bits : Mask) : Option Poly :=
  let x := clusterAssignment s axis color bits
  if s.localChecks eta gamma axis color x then
    some (product s.width (clusterFactors s eta axis color (s.incidences.zip mask) x))
  else none

theorem full_sum (s : Scheme I H) (eta gamma : H) (axis color : Nat) (mask : Mask) :
    sumPrefix (emission s eta gamma axis color mask)
      (assignmentWords s axis color) (assignmentWords s axis color).length =
      schemeClusterSum s eta gamma axis color (s.incidences.zip mask) := by
  rw [sumPrefix_all]
  have he : (fun (a : Poly) (bits : Mask) =>
      match emission s eta gamma axis color mask bits with
      | none => a
      | some p => add a p) =
      (fun (a : Poly) (bits : Mask) =>
        if s.localChecks eta gamma axis color (clusterAssignment s axis color bits) then
          add a (product s.width
            (clusterFactors s eta axis color (s.incidences.zip mask)
              (clusterAssignment s axis color bits)))
        else a) := by
    funext a bits
    by_cases h : s.localChecks eta gamma axis color (clusterAssignment s axis color bits) = true <;>
      simp [emission,h]
  calc
    _ = (assignmentWords s axis color).foldl
        (fun a bits => if s.localChecks eta gamma axis color (clusterAssignment s axis color bits) then
          add a (product s.width (clusterFactors s eta axis color (s.incidences.zip mask)
            (clusterAssignment s axis color bits))) else a) [] :=
      congrArg (fun fn : Poly → Mask → Poly => (assignmentWords s axis color).foldl fn []) he
    _ = _ := rfl

/-- Actual assignment products satisfy the producer rectangle and the
absolute coefficient mass reserve, including an empty factor list. -/
theorem scheduled_emission_resources (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis color : Nat) (mask bits : Mask) (q : Poly) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let b := 3*universalK (4*r)+1
    let F := s.predicates.length+s.incidences.length
    emission s (s.unpack eta) (s.unpack gamma) axis color mask bits = some q →
    KeysWithin (BoundedKey s.width (producerDegree r N f)) q ∧
      (keys q).Nodup ∧ coefficientMass q ≤ 2^(factorExponent s b*F) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  let x := clusterAssignment s axis color bits
  let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
  let b := 3*universalK (4*r)+1
  let F := s.predicates.length+s.incidences.length
  let D := s.width*scheduledCap 1 r r N
  intro h
  change (if s.localChecks (s.unpack eta) (s.unpack gamma) axis color x then
    some (product s.width fs) else none) = some q at h
  split at h
  · have hq : product s.width fs = q := Option.some.inj h
    subst q
    obtain ⟨hlen,hf⟩ := scheduled_inner_factors r N f hr hv eta he axis color mask x
    obtain ⟨_,_,_,_,_,_,hd,_,_,_⟩ := producer_dimensions r N f hr hv
    have hlen' : fs.length ≤ F := hlen
    have hd' : F*D ≤ producerDegree r N f := hd
    obtain ⟨hk,hn⟩ := product_support_prefix s.width D fs
      (fun p hp => (hf p hp).1)
    refine ⟨?_,hn,?_⟩
    · intro e he'
      have hkey := hk e he'
      exact ⟨hkey.1,fun j hj => (hkey.2 j hj).trans
        ((Nat.mul_le_mul_right D hlen').trans hd')⟩
    · calc
        _ ≤ (fs.map coefficientMass).prod := coefficientMass_product _ _
        _ ≤ (2^(factorExponent s b))^fs.length :=
          prod_le_pow fs coefficientMass _ (fun p hp => (hf p hp).2.2)
        _ ≤ (2^(factorExponent s b))^F :=
          Nat.pow_le_pow_right (Nat.two_pow_pos _) hlen'
        _ = _ := (Nat.pow_mul 2 (factorExponent s b) F).symm
  · contradiction

/-- The actual split, including every rejected assignment, supplies
the joint pre-cancellation mass and key invariants used by P09. -/
theorem scheduled_next_admission (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis color : Nat) (mask : Mask) (pre : List Mask) (bits : Mask)
    (rest : List Mask) (q : Poly) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let emit := emission s (s.unpack eta) (s.unpack gamma) axis color mask
    let b := 3*universalK (4*r)+1
    let a := sumPrefix emit pre pre.length
    assignmentWords s axis color = pre++bits::rest →
    emit bits = some q →
    KeysWithin (BoundedKey s.width (producerDegree r N f)) a ∧
      (keys a).Nodup ∧ KeysWithin (BoundedKey s.width (producerDegree r N f)) q ∧
      (keys q).Nodup ∧ coefficientMass a+coefficientMass q ≤ 2^(colorExponent s b) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  let emit := emission s (s.unpack eta) (s.unpack gamma) axis color mask
  let b := 3*universalK (4*r)+1
  let F := s.predicates.length+s.incidences.length
  let C := 2^(factorExponent s b*F)
  intro hsplit hq
  have hr' (w : Mask) (p : Poly) (hp : emit w = some p) :
      KeysWithin (BoundedKey s.width (producerDegree r N f)) p ∧
        (keys p).Nodup ∧ coefficientMass p ≤ C :=
    scheduled_emission_resources r N f hr hv eta gamma he axis color mask w p hp
  have hm : (pre++bits::rest).length*C ≤ 2^(colorExponent s b) := by
    change assignmentWords s axis color = pre++bits::rest at hsplit
    rw [← hsplit]
    unfold assignmentWords
    rw [words_length]
    let k := ((List.range s.variables.length).filter
      (fun j => (s.variables[j]!)[axis]! == color)).length
    have hk : k ≤ s.variables.length := by
      dsimp [k]
      simpa using List.length_filter_le
        (fun j => (s.variables[j]!)[axis]! == color) (List.range s.variables.length)
    change 2^k * 2^(factorExponent s b*F) ≤ 2^(colorExponent s b)
    rw [← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold colorExponent
    exact Nat.add_le_add_right hk _
  obtain ⟨ha,hn,hqk,hjoint⟩ := sumNext_admission s.width
    (producerDegree r N f) (colorExponent s b) C emit pre bits rest q
    (fun w _ p hp => ⟨(hr' w p hp).1,(hr' w p hp).2.2⟩) hq hm
  exact ⟨ha,hn,hqk,(hr' bits q hq).2.1,hjoint⟩

#print axioms full_sum
#print axioms scheduled_emission_resources
#print axioms scheduled_next_admission
end GIR.Complexity.ClusterAssignmentAdmission
