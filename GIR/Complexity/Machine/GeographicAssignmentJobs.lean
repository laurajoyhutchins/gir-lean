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

#print axioms assignmentWord_exact
#print axioms clause_value
#print axioms factor_values
#print axioms job_value
#print axioms jobs_value
#print axioms jobs_length
end GIR.Complexity.GeographicAssignmentJobs
