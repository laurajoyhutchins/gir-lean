import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import GIR.Complexity.Machine.MeasuredIteration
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

/-- The physical framing work surrounding one successful callback is
proved once, for both time and peak-space consumers. -/
theorem body_eval {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (bits : List Bool) (rest : List (List Bool)) (suffix : List Bool)
    (a middle : State r s) (n : Nat)
    (hcallback : Eval callback n
      (RecordPrograms.state p a false true false (Encoding.encodeList id rest ++ suffix) bits.reverse)
      (RecordPrograms.state p middle false true false (Encoding.encodeList id rest ++ suffix) [])) :
    Eval (RecordPrograms.body p callback) (6*bits.length+4+(n+2))
      (RecordPrograms.afterTag p a (bits::rest) suffix)
      (RecordPrograms.afterTag p middle rest suffix) := by
  let tail := Encoding.encodeList id rest ++ suffix
  have hreader : Eval (RecordPrograms.reader p) (6*bits.length+4)
      (RecordPrograms.afterTag p a (bits::rest) suffix)
      (RecordPrograms.state p a false true false tail bits.reverse) := by
    simpa [RecordPrograms.afterTag,tail] using
      RecordPrograms.reader_eval p a bits tail [] true true false
  have hbranch : Eval
      (.ite p.found (RecordPrograms.atom (.set p.tag false))
        (RecordPrograms.atom (.pop p.source p.tag p.present))) 2
      (RecordPrograms.state p middle false true false tail [])
      (RecordPrograms.afterTag p middle (rest) suffix) := by
    apply Eval.ite_false (by simp)
    exact RecordPrograms.pop_list_eval p middle (rest) suffix false true
  exact hreader.seq (hcallback.seq hbranch)

/-- Compose the actual parser, a certified callback and the next-tag
branch. Only the reader's local time is used as a space allowance. -/
theorem body_peak_eval {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (bits : List Bool) (rest : List (List Bool)) (suffix : List Bool)
    (a middle : State r s) (n S : Nat)
    (hreaderSpace : stackBits (RecordPrograms.afterTag p a (bits::rest) suffix).stacks+
      (6*bits.length+4) ≤ S)
    (hcallback : ProducerControl.PeakEval S callback n
      (RecordPrograms.state p a false true false (Encoding.encodeList id rest ++ suffix) bits.reverse)
      (RecordPrograms.state p middle false true false (Encoding.encodeList id rest ++ suffix) [])) :
    ProducerControl.PeakEval (S+2) (RecordPrograms.body p callback) (6*bits.length+4+(n+2))
      (RecordPrograms.afterTag p a (bits::rest) suffix)
      (RecordPrograms.afterTag p middle rest suffix) := by
  let tail := Encoding.encodeList id rest ++ suffix
  have hreader : Eval (RecordPrograms.reader p) (6*bits.length+4)
      (RecordPrograms.afterTag p a (bits::rest) suffix)
      (RecordPrograms.state p a false true false tail bits.reverse) := by
    simpa [RecordPrograms.afterTag,tail] using
      RecordPrograms.reader_eval p a bits tail [] true true false
  have hbranch : Eval
      (.ite p.found (RecordPrograms.atom (.set p.tag false))
        (RecordPrograms.atom (.pop p.source p.tag p.present))) 2
      (RecordPrograms.state p middle false true false tail [])
      (RecordPrograms.afterTag p middle rest suffix) := by
    apply Eval.ite_false (by simp)
    exact RecordPrograms.pop_list_eval p middle rest suffix false true
  have hr := ProducerControl.PeakEval.of_eval hreader (S := S+2) (by omega)
  have he : stackBits (RecordPrograms.state p middle false true false tail []).stacks ≤ S := by
    obtain ⟨ht,hs⟩ := hcallback.compiled_halt p.source p.payload
    exact hs (n+1) _ le_rfl ht
  have hb := ProducerControl.PeakEval.of_eval hbranch (S := S+2) (by omega)
  exact hr.seq ((hcallback.mono (by omega)).seq hb)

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
    have hbody := body_eval p callback bits (es.map payload) suffix a middle n hcallback
    refine ⟨_,_,?_,hbody,middle,hmid,rfl⟩
    simp only [budget_cons]
    change (6*(payload e).length+4+(n+2))+(1+budget payload cost es)+1 ≤ _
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

/-- Framing can only add the two explicitly supplied words to the
existing live stack allowance (overwritten words are not charged twice). -/
theorem state_space_le {r s : Nat} (p : RecordPrograms.Ports r s) (a : State r s)
    (v pr f : Bool) (src out : List Bool) :
    stackBits (RecordPrograms.state p a v pr f src out).stacks ≤
      stackBits a.stacks + src.length + out.length := by
  have h₁ := stackBits_update a.stacks p.source src
  have h₂ := stackBits_update (Function.update a.stacks p.source src) p.payload out
  change stackBits (Function.update (Function.update a.stacks p.source src) p.payload out) ≤ _
  omega

theorem afterTag_space_le {r s : Nat} (p : RecordPrograms.Ports r s) (a : State r s)
    (records : List (List Bool)) (suffix : List Bool) :
    stackBits (RecordPrograms.afterTag p a records suffix).stacks ≤
      stackBits a.stacks + (Encoding.encodeList id records).length + suffix.length := by
  cases records with
  | nil =>
    have h := state_space_le p a false true false suffix []
    simp only [RecordPrograms.afterTag,Encoding.encodeList,List.length_cons,List.length_nil] 
    simp only [List.length_nil,Nat.add_zero] at h
    omega
  | cons bits rest =>
    have h := state_space_le p a true true false
      (Encoding.frame bits ++ (Encoding.encodeList id rest ++ suffix)) []
    simp only [RecordPrograms.afterTag,Encoding.encodeList,List.length_cons,List.length_append,id_eq]
    simp only [List.length_append,List.length_nil,Nat.add_zero] at h
    omega

/-- Only the two overwritten framing ports are cleared in this
proof-side state. No additional physical allocation is implied. -/
def workspace {r s : Nat} (p : RecordPrograms.Ports r s) (a : State r s) : State r s :=
  RecordPrograms.state p a false true false [] []

theorem state_workspace {r s : Nat} (p : RecordPrograms.Ports r s) (a : State r s)
    (v pr f : Bool) (src out : List Bool) :
    RecordPrograms.state p (workspace p a) v pr f src out =
      RecordPrograms.state p a v pr f src out := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    by_cases ht : i = p.tag <;> by_cases hp : i = p.present <;> by_cases hf : i = p.found <;>
      simp_all [workspace,RecordPrograms.state,Function.update_apply]
  · funext i
    by_cases hs : i = p.source <;> by_cases ho : i = p.payload <;>
      simp_all [workspace,RecordPrograms.state,Function.update_apply]

theorem afterTag_workspace {r s : Nat} (p : RecordPrograms.Ports r s) (a : State r s)
    (records : List (List Bool)) (suffix : List Bool) :
    RecordPrograms.afterTag p (workspace p a) records suffix =
      RecordPrograms.afterTag p a records suffix := by
  cases records <;> simp only [RecordPrograms.afterTag,state_workspace]

/-- Each visit has a local resource envelope. This bounds live space by
the largest admitted body allowance, rather than the sum of callback
times over the entire scan. The callback itself is still physically run. -/
theorem loop_certified_run {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (invariant : List α → State r s → Prop) (suffix : List Bool) (S : Nat)
    (contract : ∀ e es a, invariant (e::es) a →
      ∃ n next, n ≤ 6*(payload e).length+cost e+6 ∧ invariant es next ∧
        ProducerControl.PeakEval S (RecordPrograms.body p callback) n
          (RecordPrograms.afterTag p a ((e::es).map payload) suffix)
          (RecordPrograms.afterTag p next (es.map payload) suffix))
    (safe : ∀ es a, invariant es a →
      stackBits (RecordPrograms.afterTag p a (es.map payload) suffix).stacks ≤ S)
    (entries : List α) (base : State r s) (h : invariant entries base) :
    ∃ n next, n ≤ 1+budget payload cost entries ∧ invariant [] next ∧
      ProducerControl.PeakEval S (RecordPrograms.loop p callback) n
        (RecordPrograms.afterTag p base (entries.map payload) suffix)
        (RecordPrograms.state p next false true false suffix []) := by
  let R : List α → State r s → Prop := fun es d =>
    ∃ a, invariant es a ∧ d = RecordPrograms.afterTag p a (es.map payload) suffix
  have guard : ∀ es d, R es d → d.regs p.tag = !es.isEmpty := by
    rintro es d ⟨a,_,rfl⟩
    cases es <;> simp [RecordPrograms.afterTag]
  have hs : ∀ es d, R es d → stackBits d.stacks ≤ S := by
    rintro es d ⟨a,ha,rfl⟩
    exact safe es a ha
  have advance : ∀ e es d, R (e::es) d →
      ∃ n next, n + (1+budget payload cost es) + 1 ≤ 1+budget payload cost (e::es) ∧
        ProducerControl.PeakEval S (RecordPrograms.body p callback) n d next ∧ R es next := by
    rintro e es d ⟨a,ha,rfl⟩
    obtain ⟨n,middle,hn,hmid,hbody⟩ := contract e es a ha
    refine ⟨n,_,?_,hbody,middle,hmid,rfl⟩
    simp only [budget_cons]
    omega
  obtain ⟨n,next,hn,he,hfinal⟩ :=
    ProducerControl.measuredListPeak p.tag (RecordPrograms.body p callback)
      (fun es => 1+budget payload cost es) S R guard hs advance (by simp)
      entries (RecordPrograms.afterTag p base (entries.map payload) suffix) ⟨base,h,rfl⟩
  obtain ⟨a,ha,rfl⟩ := hfinal
  exact ⟨n,a,hn,ha,he⟩

theorem loop_peak_run {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (invariant : List α → State r s → Prop) (suffix : List Bool) (S : Nat)
    (contract : Contract p callback payload cost invariant suffix)
    (safe : ∀ es a, invariant es a →
      stackBits (RecordPrograms.afterTag p a (es.map payload) suffix).stacks ≤ S)
    (room : ∀ e es a, invariant (e::es) a →
      stackBits (RecordPrograms.afterTag p a ((e::es).map payload) suffix).stacks +
        (6*(payload e).length+cost e+6) ≤ S)
    (entries : List α) (base : State r s) (h : invariant entries base) :
    ∃ n next, n ≤ 1+budget payload cost entries ∧ invariant [] next ∧
      ProducerControl.PeakEval S (RecordPrograms.loop p callback) n
        (RecordPrograms.afterTag p base (entries.map payload) suffix)
        (RecordPrograms.state p next false true false suffix []) := by
  apply loop_certified_run p callback payload cost invariant suffix S _ safe entries base h
  intro e es a ha
  obtain ⟨n,middle,hn,hmid,hcallback⟩ := contract e es a ha
  have hb := body_eval p callback (payload e) (es.map payload) suffix a middle n hcallback
  have hr := room e es a ha
  exact ⟨_,middle,by omega,hmid,ProducerControl.PeakEval.of_eval hb (by omega)⟩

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

/-- Exact fold with a maximum per-visit physical space allowance. -/
theorem loop_fold_certified_run {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (admitted : List α → State r s → Prop) (observe : State r s → β)
    (update : β → α → β) (suffix : List Bool) (S : Nat)
    (contract : ∀ e es a, admitted (e::es) a →
      ∃ n next, n ≤ 6*(payload e).length+cost e+6 ∧ admitted es next ∧
        observe next = update (observe a) e ∧
        ProducerControl.PeakEval S (RecordPrograms.body p callback) n
          (RecordPrograms.afterTag p a ((e::es).map payload) suffix)
          (RecordPrograms.afterTag p next (es.map payload) suffix))
    (safe : ∀ es a, admitted es a →
      stackBits (RecordPrograms.afterTag p a (es.map payload) suffix).stacks ≤ S)
    (entries : List α) (base : State r s) (h : admitted entries base) :
    ∃ n next, n ≤ 1+budget payload cost entries ∧ admitted [] next ∧
      observe next = entries.foldl update (observe base) ∧
      ProducerControl.PeakEval S (RecordPrograms.loop p callback) n
        (RecordPrograms.afterTag p base (entries.map payload) suffix)
        (RecordPrograms.state p next false true false suffix []) := by
  let target := entries.foldl update (observe base)
  let R := ProducerControl.FoldInvariant admitted observe update target
  have hc : ∀ e es a, R (e::es) a →
      ∃ n next, n ≤ 6*(payload e).length+cost e+6 ∧ R es next ∧
        ProducerControl.PeakEval S (RecordPrograms.body p callback) n
          (RecordPrograms.afterTag p a ((e::es).map payload) suffix)
          (RecordPrograms.afterTag p next (es.map payload) suffix) := by
    intro e es a ha
    obtain ⟨n,next,hn,hnext,hvalue,he⟩ := contract e es a ha.1
    exact ⟨n,next,hn,ProducerControl.FoldInvariant.advance admitted observe update target e es a next ha hnext hvalue,he⟩
  obtain ⟨n,next,hn,hfinal,he⟩ :=
    loop_certified_run p callback payload cost R suffix S hc
      (fun es a ha => safe es a ha.1)
      entries base ⟨h,rfl⟩
  exact ⟨n,next,hn,hfinal.1,hfinal.2,he⟩

theorem loop_fold_peak_run {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (admitted : List α → State r s → Prop) (observe : State r s → β)
    (update : β → α → β) (suffix : List Bool) (S : Nat)
    (contract : FoldContract p callback payload cost admitted observe update suffix)
    (safe : ∀ es a, admitted es a →
      stackBits (RecordPrograms.afterTag p a (es.map payload) suffix).stacks ≤ S)
    (room : ∀ e es a, admitted (e::es) a →
      stackBits (RecordPrograms.afterTag p a ((e::es).map payload) suffix).stacks +
        (6*(payload e).length+cost e+6) ≤ S)
    (entries : List α) (base : State r s) (h : admitted entries base) :
    ∃ n next, n ≤ 1+budget payload cost entries ∧ admitted [] next ∧
      observe next = entries.foldl update (observe base) ∧
      ProducerControl.PeakEval S (RecordPrograms.loop p callback) n
        (RecordPrograms.afterTag p base (entries.map payload) suffix)
        (RecordPrograms.state p next false true false suffix []) := by
  apply loop_fold_certified_run p callback payload cost admitted observe update suffix S _ safe entries base h
  intro e es a ha
  obtain ⟨n,middle,hn,hmid,hv,hcallback⟩ := contract e es a ha
  have hb := body_eval p callback (payload e) (es.map payload) suffix a middle n hcallback
  have hr := room e es a ha
  exact ⟨_,middle,by omega,hmid,hv,ProducerControl.PeakEval.of_eval hb (by omega)⟩

/-- Admit certified bodies using original record membership and an
initial archive bound, without exposing either invariant to consumers. -/
theorem loop_fold_certified_uniform_run {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (admitted : List α → State r s → Prop) (observe : State r s → β)
    (update : β → α → β) (suffix : List Bool) (W S : Nat)
    (workspace_bound : ∀ es a, admitted es a → stackBits (workspace p a).stacks ≤ W)
    (entries : List α) (base : State r s) (h : admitted entries base)
    (safeBudget : W+(Encoding.encodeList id (entries.map payload)).length+suffix.length ≤ S)
    (contract : ∀ e es a, admitted (e::es) a → e ∈ entries →
      (Encoding.encodeList id ((e::es).map payload)).length ≤
        (Encoding.encodeList id (entries.map payload)).length →
      ∃ n next, n ≤ 6*(payload e).length+cost e+6 ∧ admitted es next ∧
        observe next = update (observe a) e ∧
        ProducerControl.PeakEval S (RecordPrograms.body p callback) n
          (RecordPrograms.afterTag p a ((e::es).map payload) suffix)
          (RecordPrograms.afterTag p next (es.map payload) suffix)) :
    ∃ n next, n ≤ 1+budget payload cost entries ∧ admitted [] next ∧
      observe next = entries.foldl update (observe base) ∧
      ProducerControl.PeakEval S (RecordPrograms.loop p callback) n
        (RecordPrograms.afterTag p base (entries.map payload) suffix)
        (RecordPrograms.state p next false true false suffix []) := by
  let L := (Encoding.encodeList id (entries.map payload)).length
  let R := fun es a => admitted es a ∧
    (∀ e ∈ es, e ∈ entries) ∧ (Encoding.encodeList id (es.map payload)).length ≤ L
  have hs : ∀ es a, R es a →
      stackBits (RecordPrograms.afterTag p a (es.map payload) suffix).stacks ≤ S := by
    intro es a ha
    have hw := workspace_bound es a ha.1
    have hf := afterTag_space_le p (workspace p a) (es.map payload) suffix
    rw [afterTag_workspace] at hf
    have hl := ha.2.2
    change W+L+suffix.length ≤ S at safeBudget
    omega
  have hc : ∀ e es a, R (e::es) a →
      ∃ n next, n ≤ 6*(payload e).length+cost e+6 ∧ R es next ∧
        observe next = update (observe a) e ∧
        ProducerControl.PeakEval S (RecordPrograms.body p callback) n
          (RecordPrograms.afterTag p a ((e::es).map payload) suffix)
          (RecordPrograms.afterTag p next (es.map payload) suffix) := by
    intro e es a ha
    obtain ⟨n,next,hn,hnext,hv,he⟩ := contract e es a ha.1 (ha.2.1 e (by simp)) ha.2.2
    have hl := ha.2.2
    change (Encoding.encodeList id ((e::es).map payload)).length ≤ L at hl
    simp only [List.map_cons,Encoding.encodeList,List.length_cons,List.length_append,id_eq] at hl
    exact ⟨n,next,hn,⟨hnext,fun x hx => ha.2.1 x (by simp [hx]),by omega⟩,hv,he⟩
  obtain ⟨n,next,hn,ha,hv,he⟩ :=
    loop_fold_certified_run p callback payload cost R observe update suffix S hc hs
      entries base ⟨h,fun _ hx => hx,le_rfl⟩
  exact ⟨n,next,hn,ha.1,hv,he⟩

/-- A bound on the nonframing workspace and the largest admitted
single visit suffices for the whole list. Membership and encoded suffix
length are maintained once here, not by individual consumers. -/
theorem loop_fold_peak_uniform_run {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (admitted : List α → State r s → Prop) (observe : State r s → β)
    (update : β → α → β) (suffix : List Bool) (W C : Nat)
    (contract : FoldContract p callback payload cost admitted observe update suffix)
    (workspace_bound : ∀ es a, admitted es a → stackBits (workspace p a).stacks ≤ W)
    (entries : List α) (base : State r s) (h : admitted entries base)
    (visit_bound : ∀ e ∈ entries, 6*(payload e).length+cost e+6 ≤ C) :
    ∃ n next, n ≤ 1+budget payload cost entries ∧ admitted [] next ∧
      observe next = entries.foldl update (observe base) ∧
      ProducerControl.PeakEval (W+(Encoding.encodeList id (entries.map payload)).length+suffix.length+C)
        (RecordPrograms.loop p callback) n
        (RecordPrograms.afterTag p base (entries.map payload) suffix)
        (RecordPrograms.state p next false true false suffix []) := by
  let L := (Encoding.encodeList id (entries.map payload)).length
  let R := fun es a => admitted es a ∧
    (∀ e ∈ es, e ∈ entries) ∧ (Encoding.encodeList id (es.map payload)).length ≤ L
  have hc : FoldContract p callback payload cost R observe update suffix := by
    intro e es a ha
    obtain ⟨n,next,hn,hnext,hv,he⟩ := contract e es a ha.1
    have hl := ha.2.2
    change (Encoding.encodeList id ((e::es).map payload)).length ≤ L at hl
    simp only [List.map_cons,Encoding.encodeList,List.length_cons,List.length_append,id_eq] at hl
    exact ⟨n,next,hn,⟨hnext,fun x hx => ha.2.1 x (by simp [hx]),by omega⟩,hv,he⟩
  have hs : ∀ es a, R es a →
      stackBits (RecordPrograms.afterTag p a (es.map payload) suffix).stacks ≤ W+L+suffix.length := by
    intro es a ha
    have hw := workspace_bound es a ha.1
    have hf := afterTag_space_le p (workspace p a) (es.map payload) suffix
    rw [afterTag_workspace] at hf
    have hl := ha.2.2
    omega
  obtain ⟨n,next,hn,ha,hv,he⟩ :=
    loop_fold_peak_run p callback payload cost R observe update suffix (W+L+suffix.length+C) hc
      (fun es a ha => (hs es a ha).trans (by omega))
      (fun e es a ha => by
        have ht := hs (e::es) a ha
        have hv := visit_bound e (ha.2.1 e (by simp))
        omega)
      entries base ⟨h,fun _ hx => hx,le_rfl⟩
  exact ⟨n,next,hn,ha.1,hv,he⟩

/-- Both physical setup instructions precede the bounded loop. The
additional two-bit allowance is local, not proportional to traversal
time. This is also valid for the empty record list. -/
theorem setup_peak {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (records : List (List Bool)) (suffix : List Bool) (base next : State r s)
    (v pr f : Bool) (S n : Nat)
    (hstart : stackBits (RecordPrograms.state p base v pr f
      (Encoding.encodeList id records ++ suffix) []).stacks ≤ S)
    (hloop : ProducerControl.PeakEval S (RecordPrograms.loop p callback) n
      (RecordPrograms.afterTag p base records suffix)
      (RecordPrograms.state p next false true false suffix [])) :
    ProducerControl.PeakEval (S+2) (RecordPrograms.iterate p callback) (1+(1+n))
      (RecordPrograms.state p base v pr f (Encoding.encodeList id records ++ suffix) [])
      (RecordPrograms.state p next false true false suffix []) := by
  have h₁ := RecordPrograms.set_found_eval p base v pr f false
    (Encoding.encodeList id records ++ suffix) []
  have h₂ := RecordPrograms.pop_list_eval p base records suffix v pr
  have hmid : stackBits (RecordPrograms.state p base v pr false
      (Encoding.encodeList id records ++ suffix) []).stacks ≤ S := hstart
  have hp₁ := ProducerControl.PeakEval.of_eval h₁ (S := S+2) (by omega)
  have hp₂ := ProducerControl.PeakEval.of_eval h₂ (S := S+2) (by omega)
  exact hp₁.seq (hp₂.seq (hloop.mono (by omega)))

/-- Full framed fold, including the two setup instructions. -/
theorem iterate_fold_run {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (payload : α → List Bool) (cost : α → Nat)
    (admitted : List α → State r s → Prop) (observe : State r s → β)
    (update : β → α → β) (suffix : List Bool)
    (contract : FoldContract p callback payload cost admitted observe update suffix)
    (entries : List α) (base : State r s) (h : admitted entries base) (v pr f : Bool) :
    ∃ n next, n ≤ 3+budget payload cost entries ∧ admitted [] next ∧
      observe next = entries.foldl update (observe base) ∧
      Eval (RecordPrograms.iterate p callback) n
        (RecordPrograms.state p base v pr f (Encoding.encodeList id (entries.map payload) ++ suffix) [])
        (RecordPrograms.state p next false true false suffix []) := by
  obtain ⟨n,next,hn,ha,hv,he⟩ := loop_fold_run p callback payload cost admitted observe update suffix
    contract entries base h
  exact ⟨1+(1+n),next,by omega,ha,hv,Eval.seq (RecordPrograms.set_found_eval p base v pr f false _ [])
    (Eval.seq (RecordPrograms.pop_list_eval p base (entries.map payload) suffix v pr) he)⟩

/-- Compatibility of the immutable vendored record budget with the
canonical GIR budget, proved once at the vendor boundary. -/
theorem vendor_budget (cost : List Bool → Nat) (records : List (List Bool)) :
    budget id cost records = RecordPrograms.budget cost records := by
  induction records with
  | nil => rfl
  | cons bits rest ih => simp only [budget_cons,id_eq,RecordPrograms.budget,ih]

/-- Full visitation without a hit/early-exit path. The continuation
invariant retains the exact ordered relational effects, even when they
are not described by a deterministic accumulator. -/
theorem iterate_visits_run {r s : Nat} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (cost : List Bool → Nat) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (contract : RecordPrograms.CallbackContractWithOn p callback (fun _ => false)
      cost invariant effect validPayload)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (valid : ∀ bits ∈ records, validPayload bits) (h : invariant base) (v pr f : Bool) :
    ∃ n next, n ≤ 3+RecordPrograms.budget cost records ∧ invariant next ∧
      RecordPrograms.Visits (fun _ => false) effect records base next ∧
      Eval (RecordPrograms.iterate p callback) n
        (RecordPrograms.state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (RecordPrograms.state p next false true false suffix []) := by
  let R : List (List Bool) → State r s → Prop := fun rest a =>
    invariant a ∧ (∀ bits ∈ rest, validPayload bits) ∧
      ∀ z, RecordPrograms.Visits (fun _ => false) effect rest a z →
        RecordPrograms.Visits (fun _ => false) effect records base z
  have hc : Contract p callback id cost R suffix := by
    intro bits rest a ha
    obtain ⟨n,next,hn,hi,hstep,he⟩ := contract bits
      (Encoding.encodeList id rest ++ suffix) a (ha.2.1 bits (by simp)) ha.1
    refine ⟨n,next,hn,⟨hi,fun b hb => ha.2.1 b (by simp [hb]),?_⟩,?_⟩
    · intro z hz
      exact ha.2.2 z (.miss rfl hstep hz)
    · simpa only [List.map_id,id_eq] using he
  obtain ⟨n,next,hn,ha,he⟩ := iterate_run p callback id cost R suffix hc records base
    ⟨h,valid,fun _ hz => hz⟩ v pr f
  rw [vendor_budget] at hn
  exact ⟨n,next,hn,ha.1,ha.2.2 next (.nil next),by simpa only [List.map_id] using he⟩

#print axioms loop_fold_peak_uniform_run
#print axioms loop_fold_peak_run
#print axioms loop_peak_run
#print axioms loop_fold_run
#print axioms loop_run
#print axioms iterate_run
end GIR.Complexity.IndexedRecordTraversal
