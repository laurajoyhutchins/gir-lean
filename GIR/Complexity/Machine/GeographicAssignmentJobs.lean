import GIR.Complexity.Machine.AssignmentPacket
import GIR.Counting.GeographicCount

/-! Canonical geographic assignment jobs. This module fixes the source
list and its order, not just the meaning of arbitrary admitted packets.
It is the pure specification of the upstream packet generator; it does
not assert physical generation of those packets. -/
namespace GIR.Complexity.GeographicAssignmentJobs
open GIR.Algebra GIR.Counting GIR.Geography GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
set_option maxHeartbeats 3000000

def assignmentWord (p : Prepared) (axis color : Nat) (bits : Mask) : List Bool :=
  (List.range p.placement.variables.length).map
    (clusterAssignment (preparedView p) axis color bits)

private theorem zip_left {α β : Type} (xs : List α) (ys : List β)
    (p : α × β) (h : p ∈ xs.zip ys) : p.1 ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons,List.mem_cons] at h
      rcases h with he | ht
      · subst p; simp
      · exact List.mem_cons_of_mem _ (ih ys ht)

theorem assignmentWord_length (p : Prepared) (axis color : Nat) (bits : Mask) :
    (assignmentWord p axis color bits).length = p.placement.variables.length := by
  simp [assignmentWord]

theorem assignmentWord_exact (p : Prepared) (axis color : Nat) (bits : Mask) :
    (fun j => (assignmentWord p axis color bits)[j]!) =
      clusterAssignment (preparedView p) axis color bits := by
  funext j
  by_cases hj : j < p.placement.variables.length
  · rw [getElem!_pos _ _ (by simpa [assignmentWord] using hj)]
    simp [assignmentWord,List.getElem_range]
  · rw [getElem!_neg _ _ (by simpa [assignmentWord] using hj)]
    symm
    unfold clusterAssignment
    apply List.any_eq_false.mpr
    intro z hz
    have hv := zip_left _ _ _ hz
    have hl := List.mem_range.mp (List.mem_filter.mp hv).1
    change z.1 < p.placement.variables.length at hl
    have hn : z.1 ≠ j := by omega
    simp [hn]

def retrievalJob (axis : Nat) (remote : Bool) (assignment : List Bool)
    (eta : List Int) (i : Incidence) : RetrievalFactorStream.Job :=
  ⟨i,axis,remote,assignment,eta⟩

def literalJob (axis : Nat) (assignment : List Bool) (eta : List Int)
    (z : Incidence × Bool) : LiteralProducer.Job :=
  ⟨retrievalJob axis false assignment eta z.1,z.2⟩

def clauseJobs (axis row : Nat) (assignment : List Bool) (eta : List Int)
    (selected : List (Incidence × Bool)) : List LiteralProducer.Job :=
  (selected.filter (fun z => z.1.edge.1 == row)).map (literalJob axis assignment eta)

def factorJobs (p : Prepared) (eta : List Int) (axis color : Nat)
    (selected : List (Incidence × Bool)) (assignment : List Bool) : List ClusterFactor.Job :=
  let rows := (List.range p.placement.predicates.length).filter
    (fun row => p.placement.predicates[row]![axis]! == color)
  let remotes := selected.filter (fun (i,b) => b &&
    p.placement.variables[i.edge.2]![axis]! == color)
  rows.map (fun row => .clause (clauseJobs axis row assignment eta selected)) ++
    remotes.map (fun z => .remote (retrievalJob axis true assignment eta z.1))

def hints (p : Prepared) (eta : List Int) : Hints :=
  unpack p.keys.length p.blocks.length eta

theorem literal_value (p : Prepared) (eta : List Int) (axis : Nat)
    (assignment : List Bool) (z : Incidence × Bool) :
    LiteralProducer.jobValue p.placement.k p (literalJob axis assignment eta z) =
      (literalFactorReceipt p (hints p eta) axis (fun j => assignment[j]!) z).1 := by
  rw [literalFactorReceipt_value]
  rcases z with ⟨i,b⟩
  cases b <;> cases hp : i.positive <;>
    simp [LiteralProducer.jobValue,LiteralProducer.value,LiteralProducer.localPoly,
      LiteralProducer.localJob,RetrievalAssembly.jobPoly,RetrievalFactorStream.jobHints,
      literalJob,retrievalJob,hints,hp,schemeLinearPart_prepared]

theorem clause_value (p : Prepared) (eta : List Int) (axis row : Nat)
    (assignment : List Bool) (selected : List (Incidence × Bool)) :
    ClausePacket.jobValue p.placement.k p (clauseJobs axis row assignment eta selected) =
      schemeClausePart (preparedView p) (hints p eta) axis row selected
        (fun j => assignment[j]!) := by
  rw [← preparedClauseReceipt_value]
  unfold ClausePacket.jobValue clauseJobs preparedClauseReceipt
  simp only [filterReceipt_exact, List.map_map, Function.comp_def,
    literal_value,physicalProductReceipt_value,addReceipt_value]
  have ha : ∀ z : Incidence × Bool, (literalJob axis assignment eta z).selected = z.2 := by
    intro z; rfl
  simp only [List.any_map,Function.comp_def,ha,PolynomialAssembly.clauseValue]
  split <;> rfl

theorem factor_values (p : Prepared) (eta : List Int) (axis color : Nat)
    (selected : List (Incidence × Bool)) (assignment : List Bool) :
    (factorJobs p eta axis color selected assignment).map (ClusterFactor.value p.placement.k p) =
      clusterFactors (preparedView p) (hints p eta) axis color selected
        (fun j => assignment[j]!) := by
  simp only [factorJobs,clusterFactors,preparedView,List.map_append,List.map_map,Function.comp_def,
    ClusterFactor.value,clause_value,ClusterFactor.remoteJob,RetrievalAssembly.jobPoly,
    retrievalJob,RetrievalFactorStream.jobHints,hints,schemeLinearPart_prepared]

def assignmentJob (p : Prepared) (eta gamma : List Int) (axis color : Nat)
    (selection bits : Mask) : AssignmentPacket.Job :=
  let x := clusterAssignment (preparedView p) axis color bits
  ⟨LocalChecksMachine.equations p (hints p eta) (hints p gamma) axis color x,
    factorJobs p eta axis color (p.incidences.zip selection) (assignmentWord p axis color bits)⟩

def jobs (p : Prepared) (eta gamma : List Int) (axis color : Nat)
    (selection : Mask) : List AssignmentPacket.Job :=
  (words (clusterVariableCount (preparedView p) axis color)).map
    (assignmentJob p eta gamma axis color selection)

theorem job_value (p : Prepared) (eta gamma : List Int) (axis color : Nat)
    (selection bits : Mask) :
    AssignmentPacket.jobValue p.placement.k p (assignmentJob p eta gamma axis color selection bits) =
      GuardedAssignment.contribution (preparedView p) (hints p eta) (hints p gamma) axis color
        (p.incidences.zip selection) bits := by
  unfold AssignmentPacket.jobValue AssignmentPacket.jobProduct assignmentJob
    GuardedAssignment.contribution
  dsimp only
  rw [LocalChecksMachine.equations_exact,factor_values,assignmentWord_exact]
  rfl

/-- Exact sparse-list identity, including the original ordering,
rejected visits, empty clauses and empty clusters. -/
theorem jobs_value (p : Prepared) (eta gamma : List Int) (axis color : Nat)
    (selection : Mask) :
    ((jobs p eta gamma axis color selection).map (AssignmentPacket.jobValue p.placement.k p)).foldl add [] =
      schemeClusterSum (preparedView p) (hints p eta) (hints p gamma) axis color
        (p.incidences.zip selection) := by
  simp only [jobs,List.map_map,Function.comp_def,job_value]
  exact GuardedAssignment.contribution_sum_exact (preparedView p) (hints p eta) (hints p gamma)
    axis color (p.incidences.zip selection)

theorem jobs_length (p : Prepared) (eta gamma : List Int) (axis color : Nat)
    (selection : Mask) :
    (jobs p eta gamma axis color selection).length =
      2^(clusterVariableCount (preparedView p) axis color) := by
  simp [jobs,words_length]

/-- The input bytes required by the concrete fused sum are determined by
the same geographic data as the original counting algorithm. -/
def sourceWord (p : Prepared) (eta gamma : List Int) (axis color : Nat)
    (selection : Mask) : List Bool :=
  encodeRecords ((jobs p eta gamma axis color selection).map
    (AssignmentPacket.jobPayload p.placement.k p))


/-- The job admission follows from zip membership, axis admission,
and enumerated advice. No separate per-packet correctness assertion. -/
theorem retrieval_admitted (p : Prepared) (axis : Nat) (remote : Bool)
    (assignment : List Bool) (eta : List Int) (i : Incidence)
    (hi : i ∈ p.incidences) (ha : axis < 2*p.placement.k)
    (hx : assignment.length = p.placement.variables.length)
    (he : eta ∈ adviceVectors (hintDomains p)) :
    RetrievalFactorStream.admittedJob p p.placement.variables.length p.placement.k
      (retrievalJob axis remote assignment eta i) :=
  ⟨hi,ha,hx,he⟩

/-- A conservative uniform envelope counts all selected slots, even
when only some belong to the current cluster. The sharper balance
bounds can replace this envelope independently of packet exactness. -/
theorem factorJobs_admitted (p : Prepared) (eta : List Int) (axis color : Nat)
    (selection : Mask) (assignment : List Bool)
    (ha : axis < 2*p.placement.k) (hx : assignment.length = p.placement.variables.length)
    (he : eta ∈ adviceVectors (hintDomains p)) :
    ∀ j ∈ factorJobs p eta axis color (p.incidences.zip selection) assignment,
      ClusterFactor.admittedJob p p.placement.variables.length p.placement.k
        (p.incidences.length+1) j := by
  intro j hj
  unfold factorJobs at hj
  simp only [List.mem_append,List.mem_map] at hj
  rcases hj with ⟨row,hrow,rfl⟩ | ⟨z,hz,rfl⟩
  · change (clauseJobs axis row assignment eta (p.incidences.zip selection)).length ≤
      p.incidences.length+1 ∧ _
    refine ⟨?_,?_⟩
    · simp only [clauseJobs,List.length_map]
      have hf := List.length_filter_le (fun z : Incidence × Bool => z.1.edge.1 == row)
        (p.incidences.zip selection)
      rw [List.length_zip] at hf
      omega
    · intro l hl
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
      have hi := zip_left p.incidences selection z (List.mem_filter.mp hz).1
      exact retrieval_admitted p axis false assignment eta z.1 hi ha hx he
  · change 1 ≤ p.incidences.length+1 ∧
      RetrievalFactorStream.admittedJob p p.placement.variables.length p.placement.k
        (retrievalJob axis true assignment eta z.1)
    exact ⟨by omega,retrieval_admitted p axis true assignment eta z.1
      (zip_left p.incidences selection z (List.mem_filter.mp hz).1) ha hx he⟩

theorem factorJobs_length_le (p : Prepared) (eta : List Int) (axis color : Nat)
    (selection : Mask) (assignment : List Bool) :
    (factorJobs p eta axis color (p.incidences.zip selection) assignment).length ≤
      p.placement.predicates.length+p.incidences.length := by
  simp only [factorJobs,List.length_append,List.length_map]
  have hl := List.length_filter_le
    (fun row => p.placement.predicates[row]![axis]! == color)
    (List.range p.placement.predicates.length)
  have hr := List.length_filter_le
    (fun z : Incidence × Bool => z.2 && p.placement.variables[z.1.edge.2]![axis]! == color)
    (p.incidences.zip selection)
  rw [List.length_range] at hl
  rw [List.length_zip] at hr
  omega

theorem jobs_admitted (p : Prepared) (eta gamma : List Int) (axis color : Nat)
    (selection : Mask) (ha : axis < 2*p.placement.k)
    (he : eta ∈ adviceVectors (hintDomains p)) :
    ∀ j ∈ jobs p eta gamma axis color selection,
      j.factors.length ≤ p.placement.predicates.length+p.incidences.length ∧
      ∀ l ∈ j.factors, ClusterFactor.admittedJob p p.placement.variables.length
        p.placement.k (p.incidences.length+1) l := by
  intro j hj
  obtain ⟨bits,hbits,rfl⟩ := List.mem_map.mp hj
  exact ⟨factorJobs_length_le p eta axis color selection (assignmentWord p axis color bits),
    factorJobs_admitted p eta axis color selection (assignmentWord p axis color bits)
      ha (assignmentWord_length p axis color bits) he⟩


def factorDegree (p : Prepared) : Nat := p.incidences.length+1
def factorCount (p : Prepared) : Nat := p.placement.predicates.length+p.incidences.length
def assignmentMassBits (p : Prepared) : Nat :=
  ((4*p.placement.k+2)*factorDegree p+1)*factorCount p
def clusterMassBits (p : Prepared) (axis color : Nat) : Nat :=
  assignmentMassBits p + clusterVariableCount (preparedView p) axis color
def assignmentCost (k H D : Nat) (p : Prepared) (j : AssignmentPacket.Job) : Nat :=
  AssignmentPacket.prepCost k p j+7+
    MeasuredPolynomialFold.budget LocalHintEquation.payload LocalChecksMachine.cost j.equations+
    AssignmentPacket.productCost k H D p j+
    2*(PolynomialAssembly.Fold.word (scalar (2*k) 1)).length+4

def sumAllowance (p : Prepared) (H : Nat) (eta gamma : List Int)
    (axis color : Nat) (selection : Mask) : Nat :=
  let k := p.placement.k
  let W := 2*k
  let D := factorDegree p
  let G := factorCount p*D
  let A := assignmentMassBits p
  let B := clusterMassBits p axis color
  let U := PolynomialAssembly.Fold.uniformVisit false
    (BatchVolumeArithmetic.upperExponent G) W B G G B ((G+1)^W) ((G+1)^W)
    (PolynomialAssembly.Fold.archiveBound W G B) (PolynomialAssembly.Fold.archiveBound W G A)
  3+MeasuredPolynomialFold.budget (AssignmentPacket.jobPayload k p)
    (fun j => FusedPolynomialProducer.visitAllowance 310 (AssignmentPacket.jobPayload k p j)
      (AssignmentPacket.jobValue k p j) (assignmentCost k H D p j) U)
    (jobs p eta gamma axis color selection)

/-- Concrete placed cluster execution from the canonical serialized
source. This is not an upstream generation theorem: sourceWord still
has to be produced by a measured machine starting from the raw CNF. -/
theorem placed_cluster_eval (g k n d H : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int) (axis color : Nat) (selection : Mask)
    (ha : axis < 2*k)
    (he : eta ∈ adviceVectors (hintDomains (prepare (place g k n (f.map (List.map Prod.fst))) d f)))
    (a : FusedPolynomialProducer.Data 394 310)
    (hr : FusedPolynomialProducer.invariant (2*k) a [])
    (suffix : List Bool) (v pr found : Bool) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    ∃ t b, Eval (FusedPolynomialProducer.commandWith AssignmentPacket.command
        AssignmentPacket.inputPort GuardedAssignment.outputPort false) t
      (RecordPrograms.state (FusedPolynomialProducer.outer 394 310) a v pr found
        (sourceWord p eta gamma axis color selection++suffix) []) b ∧
      t ≤ sumAllowance p H eta gamma axis color selection ∧
      FusedPolynomialProducer.invariant (2*k) b
        (schemeClusterSum (preparedView p) (hints p eta) (hints p gamma) axis color
          (p.incidences.zip selection)) ∧
      b.stacks (FusedPolynomialProducer.source 310) = suffix ∧
      b.stacks (FusedPolynomialProducer.payload 310) = [] := by
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  let js := jobs p eta gamma axis color selection
  have hk : p.placement.k = k := rfl
  have hn : p.placement.variables.length = n := by
    simp [p,prepare,place]
  have hj := jobs_admitted p eta gamma axis color selection (by simpa only [hk] using ha) he
  have hsize : ∀ j ∈ js, j.factors.length ≤ factorCount p := fun j hj' => (hj j hj').1
  have hadm : ∀ j ∈ js, ∀ l ∈ j.factors, ClusterFactor.admittedJob p n k (factorDegree p) l := by
    intro j hj' l hl
    simpa only [hn,hk,factorDegree] using (hj j hj').2 l hl
  have hm : js.length*2^(((4*k+2)*factorDegree p+1)*factorCount p) ≤
      2^(clusterMassBits p axis color) := by
    rw [show js.length = 2^(clusterVariableCount (preparedView p) axis color) from jobs_length _ _ _ _ _ _]
    simp only [clusterMassBits,assignmentMassBits,hk,Nat.pow_add]
    exact Nat.le_of_eq (Nat.mul_comm _ _)
  obtain ⟨t,b,he',ht,hb,hs,hpay⟩ :=
    AssignmentPacket.placed_sum_eval g k n d H (factorDegree p) (factorCount p)
      (clusterMassBits p axis color) f hg hcolor hv js hsize hadm hm a hr suffix v pr found
  have hval :
      (js.map (AssignmentPacket.jobValue k p)).foldl add [] =
        schemeClusterSum (preparedView p) (hints p eta) (hints p gamma) axis color
          (p.incidences.zip selection) := by
    simpa only [hk] using jobs_value p eta gamma axis color selection
  change FusedPolynomialProducer.invariant (2*k) b
    ((js.map (AssignmentPacket.jobValue k p)).foldl add []) at hb
  rw [hval] at hb
  refine ⟨t,b,?_,?_,hb,hs,hpay⟩
  · simpa only [sourceWord,hk,js,AssignmentPacket.command] using he'
  · simpa only [sumAllowance,assignmentCost,assignmentMassBits,hk,js,
      AssignmentPacket.jobValue] using ht

#print axioms placed_cluster_eval

#print axioms jobs_admitted

#print axioms assignmentWord_exact
#print axioms clause_value
#print axioms factor_values
#print axioms job_value
#print axioms jobs_value
#print axioms jobs_length
end GIR.Complexity.GeographicAssignmentJobs
