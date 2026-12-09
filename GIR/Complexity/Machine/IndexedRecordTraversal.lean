import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import GIR.Complexity.Machine.MeasuredIteration

/-! Dependent admission for the existing physical full-list iterator.
The invariant sees the exact remaining typed records. This allows a
consumable mass budget and does not change any machine instruction. -/
namespace GIR.Complexity.IndexedRecordTraversal
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def budget (payload : α → List Bool) (cost : α → Nat) : List α → Nat
  | [] => 0
  | e::es => 6*(payload e).length + cost e + 7 + budget payload cost es

/-- A single correspondence between the physical record budget and the
sum of its per-record allowances. Domain-specific budgets use this lemma
instead of proving their own list induction. -/
theorem budget_eq_sum (payload : α → List Bool) (cost : α → Nat) (entries : List α) :
    budget payload cost entries =
      (entries.map (fun e => 6*(payload e).length+cost e+7)).sum := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp only [budget,List.map_cons,List.sum_cons,ih]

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
    refine ⟨_,_,?_,hreader.seq (hcallback.seq hbranch),middle,hmid,rfl⟩
    simp only [budget]
    change (6*(payload e).length+4+(n+2))+(1+budget payload cost es)+1 ≤ _
    omega
  obtain ⟨n,next,hn,he,hfinal⟩ :=
    ProducerControl.measuredList p.tag (RecordPrograms.body p callback)
      (fun es => 1+budget payload cost es) R guard advance (by simp [budget])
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

#print axioms budget_eq_sum
#print axioms loop_run
#print axioms iterate_run
end GIR.Complexity.IndexedRecordTraversal
