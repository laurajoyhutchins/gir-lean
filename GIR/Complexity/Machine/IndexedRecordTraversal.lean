import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import GIR.Complexity.Machine.CostedPlan
import GIR.Complexity.Representation.RecordBudget

/-! Dependent admission for the existing physical full-list iterator.
The invariant sees the exact remaining typed records. This allows a
consumable mass budget and does not change any machine instruction. -/
namespace GIR.Complexity.IndexedRecordTraversal
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Contract {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (invariant : List α → StructuredProgram.State r s → Prop) (suffix : List Bool) : Prop :=
  ∀ e es base, invariant (e::es) base →
    ∃ n next, n ≤ cost e ∧ invariant es next ∧
      Eval callback n
        (RecordPrograms.state p base false true false
          (Encoding.encodeList id (es.map payload) ++ suffix) (payload e).reverse)
        (RecordPrograms.state p next false true false
          (Encoding.encodeList id (es.map payload) ++ suffix) [])

/-- The one-record parser/callback/guard transition is shared by exact
native accounting and semantic macro admission. No command is changed. -/
theorem body_run {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (invariant : List α → State r s → Prop) (suffix : List Bool)
    (contract : Contract p callback payload cost invariant suffix)
    (e : α) (es : List α) (a : State r s) (ha : invariant (e::es) a) :
    ∃ n next, n ≤ 6*(payload e).length+cost e+6 ∧ invariant es next ∧
      Eval (RecordPrograms.body p callback) n
        (RecordPrograms.afterTag p a ((e::es).map payload) suffix)
        (RecordPrograms.afterTag p next (es.map payload) suffix) := by
  let bits := payload e
  let tail := Encoding.encodeList id (es.map payload) ++ suffix
  obtain ⟨n,middle,hn,hmid,hcallback⟩ := contract e es a ha
  have hreader : Eval (RecordPrograms.reader p) (6*bits.length+4)
      (RecordPrograms.afterTag p a (bits::es.map payload) suffix)
      (RecordPrograms.state p a false true false tail bits.reverse) := by
    simpa [RecordPrograms.afterTag,tail] using
      RecordPrograms.reader_eval p a bits tail [] true true false
  have hbranch : Eval
      (.ite p.found (RecordPrograms.atom (.set p.tag false))
        (RecordPrograms.atom (.pop p.source p.tag p.present))) 2
      (RecordPrograms.state p middle false true false tail [])
      (RecordPrograms.afterTag p middle (es.map payload) suffix) := by
    apply Eval.ite_false (by simp)
    exact RecordPrograms.pop_list_eval p middle (es.map payload) suffix false true
  refine ⟨_,middle,?_,hmid,hreader.seq (hcallback.seq hbranch)⟩
  omega

/-- Every real record is read exactly once. Unlike a state-only callback
contract, induction passes the reduced remaining-input resource to the
next visit. The original fixed parser/loop is used unchanged. -/
theorem loop_run {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (invariant : List α → StructuredProgram.State r s → Prop) (suffix : List Bool)
    (contract : Contract p callback payload cost invariant suffix)
    (entries : List α) (base : StructuredProgram.State r s) (h : invariant entries base) :
    ∃ n next, n ≤ 1 + budget payload cost entries ∧ invariant [] next ∧
      Eval (RecordPrograms.loop p callback) n
        (RecordPrograms.afterTag p base (entries.map payload) suffix)
        (RecordPrograms.state p next false true false suffix []) := by
  let R : List α → State r s → Prop := fun es d =>
    ∃ a, invariant es a ∧ d = RecordPrograms.afterTag p a (es.map payload) suffix
  have guard : ∀ es d, R es d → d.regs p.tag = !es.isEmpty := by
    rintro es d ⟨a,_,rfl⟩
    cases es <;> simp [RecordPrograms.afterTag]
  have advance : ∀ e es d, R (e::es) d →
      ∃ n next, n + (1+budget payload cost es) + 1 ≤ 1+budget payload cost (e::es) ∧
        Eval (RecordPrograms.body p callback) n d next ∧ R es next := by
    rintro e es d ⟨a,ha,rfl⟩
    obtain ⟨n,middle,hn,hmid,he⟩ :=
      body_run p callback payload cost invariant suffix contract e es a ha
    refine ⟨n,_,?_,he,middle,hmid,rfl⟩
    simp only [budget_cons]
    omega
  obtain ⟨n,next,hn,he,hfinal⟩ :=
    ProducerControl.measuredList p.tag (RecordPrograms.body p callback)
      (fun es => 1+budget payload cost es) R guard advance (by simp)
      entries (RecordPrograms.afterTag p base (entries.map payload) suffix)
      ⟨base,h,rfl⟩
  obtain ⟨a,ha,heq⟩ := hfinal
  rw [heq] at he
  exact ⟨n,a,hn,ha,he⟩

theorem iterate_run {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (invariant : List α → StructuredProgram.State r s → Prop) (suffix : List Bool)
    (contract : Contract p callback payload cost invariant suffix)
    (entries : List α) (base : StructuredProgram.State r s) (h : invariant entries base)
    (v pr f : Bool) :
    ∃ n next, n ≤ 3 + budget payload cost entries ∧ invariant [] next ∧
      Eval (RecordPrograms.iterate p callback) n
        (RecordPrograms.state p base v pr f (Encoding.encodeList id (entries.map payload) ++ suffix) [])
        (RecordPrograms.state p next false true false suffix []) := by
  obtain ⟨n,next,hn,hnext,hloop⟩ := loop_run p callback payload cost invariant suffix
    contract entries base h
  refine ⟨1+(1+n),next,by omega,hnext,?_⟩
  exact Eval.seq (RecordPrograms.set_found_eval p base v pr f false _ [])
    (Eval.seq (RecordPrograms.pop_list_eval p base (entries.map payload) suffix v pr) hloop)

/-- Semantic boundary with a local, remaining-record allowance. The resource
dimension is an admission parameter, not a cost oracle. -/
def planBoundary {r s : Nat} (p : RecordPrograms.Ports r s)
    (payload : α → List Bool) (cost : α → Nat)
    (invariant : List α → State r s → Prop) (suffix : List Bool)
    (C d : Nat) : CostedPlan.Boundary r s (List α) :=
  fun X es st => ∃ base, invariant es base ∧
    (∀ e ∈ es, 6*(payload e).length+cost e+6 ≤ CoarseSimulation.localAllowance C d X) ∧
    st = RecordPrograms.afterTag p base (es.map payload) suffix

/-- Admit the actual indexed record loop as one fixed costed plan.
The same body_run proves each visit; measuredWalkCertificate supplies
the only traversal induction. The terminal guard is charged once. -/
def loopPlan {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (invariant : List α → State r s → Prop) (suffix : List Bool)
    (contract : Contract p callback payload cost invariant suffix) (C d : Nat) :
    CostedPlan.Plan C d (planBoundary p payload cost invariant suffix C d)
      (fun X es st => planBoundary p payload cost invariant suffix C d X es st ∧
        !es.isEmpty = false) := by
  let R := planBoundary p payload cost invariant suffix C d
  let running := fun es : List α => !es.isEmpty
  let body : CostedPlan.Plan C d (fun X es st => R X es st ∧ running es = true) R :=
    CostedPlan.ofBlock (RecordPrograms.body p callback) List.tail (by
      intro X es st h
      rcases h with ⟨⟨a,ha,hcost,rfl⟩,hrun⟩
      cases es with
      | nil => simp [running] at hrun
      | cons e es =>
        obtain ⟨n,next,hn,hnext,he⟩ :=
          body_run p callback payload cost invariant suffix contract e es a ha
        exact ⟨n,_,.block he (hn.trans (hcost e (by simp))),
          next,hnext,(fun t ht => hcost t (List.mem_cons_of_mem _ ht)),rfl⟩)
  refine CostedPlan.whilePlan p.tag running body List.length (fun _ => [])
    (fun k _ => 2*k+1) ?_ ?_ ?_ ?_ ?_
  · rintro X es st ⟨a,_,_,rfl⟩
    cases es <;> simp [running,RecordPrograms.afterTag]
  · intro X es st _
    exact ProducerControl.listCursorWalk es
  · intros; rfl
  · intro a; decide
  · intro k a _
    change 1+(2*k+1)+1 ≤ 2*(k+1)+1
    omega

/-- Ordered accumulator contract: admission remains a property of the
remaining records; the callback proves only the one-record transition. -/
abbrev FoldContract {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (admitted : List α → State r s → Prop) (observe : State r s → β)
    (update : β → α → β) (suffix : List Bool) : Prop :=
  ∀ e es base, admitted (e::es) base →
    ∃ n next, n ≤ cost e ∧ admitted es next ∧
      observe next = update (observe base) e ∧
      Eval callback n
        (RecordPrograms.state p base false true false
          (Encoding.encodeList id (es.map payload) ++ suffix) (payload e).reverse)
        (RecordPrograms.state p next false true false
          (Encoding.encodeList id (es.map payload) ++ suffix) [])

/-- The fold invariant and its preservation are generic; the physical
parser and iteration are still certified by loop_run. -/
theorem loop_fold_run {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (admitted : List α → State r s → Prop) (observe : State r s → β)
    (update : β → α → β) (suffix : List Bool)
    (contract : FoldContract p callback payload cost admitted observe update suffix)
    (entries : List α) (base : State r s) (h : admitted entries base) :
    ∃ n next, n ≤ 1+budget payload cost entries ∧ admitted [] next ∧
      observe next = entries.foldl update (observe base) ∧
      Eval (RecordPrograms.loop p callback) n
        (RecordPrograms.afterTag p base (entries.map payload) suffix)
        (RecordPrograms.state p next false true false suffix []) := by
  let target := entries.foldl update (observe base)
  let R := ProducerControl.FoldInvariant admitted observe update target
  have hc : Contract p callback payload cost R suffix := by
    intro e es a ha
    obtain ⟨n,next,hn,hnext,hvalue,he⟩ := contract e es a ha.1
    exact ⟨n,next,hn,ProducerControl.FoldInvariant.advance admitted observe update target e es a next ha hnext hvalue,he⟩
  obtain ⟨n,next,hn,hfinal,he⟩ :=
    loop_run p callback payload cost R suffix hc entries base ⟨h,rfl⟩
  exact ⟨n,next,hn,hfinal.1,hfinal.2,he⟩

#print axioms body_run
#print axioms loopPlan
#print axioms loop_fold_run
#print axioms loop_run
#print axioms iterate_run
end GIR.Complexity.IndexedRecordTraversal
