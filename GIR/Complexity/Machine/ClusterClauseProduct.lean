import GIR.Complexity.Machine.ClausePacket

/-! A clause-product cluster component. Each clause is executed from
its own prepared packet and immediately multiplied into the accumulator.
The bound on clause length is global to the visit list. The complete
cluster will append the remote incidence factors and guard the product
by the local consistency check. -/
namespace GIR.Complexity.ClusterClauseProduct
open GIR.Algebra GIR.Geography GIR.RobustRetrieval GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open PolynomialAssembly.Fold (word)

abbrev Job := List LiteralProducer.Job
abbrev Data := FusedPolynomialProducer.Data 297 239
abbrev Code := FusedPolynomialProducer.Code 297 239
def command : Code :=
  FusedPolynomialProducer.commandWith ClausePacket.command ClausePacket.inputPort
    ClausePacket.outputPort true

theorem placed_eval (g k n d H D : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (clauses : List Job)
    (hsize : ∀ j ∈ clauses, j.length ≤ D)
    (hjobs : ∀ j ∈ clauses, ∀ l ∈ j, RetrievalFactorStream.admittedJob
      (prepare (place g k n (f.map (List.map Prod.fst))) d f) n k (LiteralProducer.localJob l))
    (a : Data) (hr : FusedPolynomialProducer.invariant (2*k) a (scalar (2*k) 1))
    (suffix : List Bool) (v pr found : Bool) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    let W := 2*k
    let A := (4*k+2)*D+1
    let G := clauses.length*D
    let B := A*clauses.length
    let U := PolynomialAssembly.Fold.uniformVisit true
      (BatchVolumeArithmetic.upperExponent G) W B G D B
      ((G+1)^W) ((D+1)^W) (PolynomialAssembly.Fold.archiveBound W G B)
      (PolynomialAssembly.Fold.archiveBound W D A)
    ∃ t b, Eval command t
      (RecordPrograms.state (FusedPolynomialProducer.outer 297 239) a v pr found
        (encodeRecords (clauses.map (ClausePacket.jobPayload k p))++suffix) []) b ∧
      t ≤ 3+MeasuredPolynomialFold.budget (ClausePacket.jobPayload k p)
        (fun j => FusedPolynomialProducer.visitAllowance 239 (ClausePacket.jobPayload k p j)
          (ClausePacket.jobValue k p j) (ClausePacket.jobCost k H p j) U) clauses ∧
      FusedPolynomialProducer.invariant W b (product W (clauses.map (ClausePacket.jobValue k p))) ∧
      b.stacks (FusedPolynomialProducer.source 239) = suffix ∧
      b.stacks (FusedPolynomialProducer.payload 239) = [] := by
  let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
  have hf (j : Job) (hj : j ∈ clauses) :
      KeysWithin (BoundedKey (2*k) D) (ClausePacket.jobValue k p j) ∧
      (keys (ClausePacket.jobValue k p j)).Nodup ∧
      coefficientMass (ClausePacket.jobValue k p j) ≤ 2^((4*k+2)*D+1) := by
    obtain ⟨hk,hn,hm⟩ := ClausePacket.jobValue_admitted g k n d H f hg hcolor hv j (hjobs j hj)
    refine ⟨?_,hn,hm.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
    · intro e he
      have h := hk e he
      exact ⟨h.1,fun x hx => (h.2 x hx).trans (hsize j hj)⟩
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left (4*k+2) (hsize j hj)) 1
  have hp (j : Job) (hj : j ∈ clauses) (base : ClauseAssembly.Data)
      (hs : base.stacks ClausePacket.inputPort = ClausePacket.jobPayload k p j)
      (hz : ∀ i : Fin 239, i ≠ ClausePacket.inputPort → base.stacks i = []) :
      ∃ t z, Eval ClausePacket.command t base z ∧ t ≤ ClausePacket.jobCost k H p j ∧
        z.stacks ClausePacket.outputPort = word (ClausePacket.jobValue k p j) := by
    obtain ⟨t,z,he,ht,hout,_,_,_⟩ := ClausePacket.placed_job_eval g k n d H f
      hg hcolor hv j (hjobs j hj) base hs hz
    exact ⟨t,z,he,ht,hout⟩
  exact FusedPolynomialProducer.product_eval ClausePacket.command ClausePacket.inputPort
    ClausePacket.outputPort (2*k) D ((4*k+2)*D+1) clauses
    (ClausePacket.jobPayload k p) (ClausePacket.jobValue k p) (ClausePacket.jobCost k H p)
    hp hf a hr suffix v pr found

#print axioms placed_eval
end GIR.Complexity.ClusterClauseProduct
