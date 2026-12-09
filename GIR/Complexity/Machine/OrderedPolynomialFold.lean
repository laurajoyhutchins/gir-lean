import GIR.Complexity.Machine.InnerFoldContract
import GIR.Complexity.Machine.IndexedRecordTraversal

/-! The ordinary StepContract requires closure under arbitrary repetitions
of any member of the input list. A finite coefficient mass allowance need
not be closed under such repetitions. Instead, qualify the callback only
at its actual ordered prefix. This is sufficient for the existing finite
record iterator and introduces no new machine instructions. -/
namespace GIR.Complexity.OrderedPolynomialFold
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open MeasuredPolynomialFold (budget)

def PrefixContract {r s : Nat} {A C : Type}
    (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (encode : A → List Bool) (step : C → A → C)
    (rel : MeasuredPolynomialFold.State r s → C → Prop) (cost : A → Nat)
    (items : List A) (initial : C) : Prop :=
  ∀ (pre : List A) (x : A) (rest : List A), items = pre ++ x::rest →
    ∀ (base : MeasuredPolynomialFold.State r s) (tail : List Bool), rel base (pre.foldl step initial) →
      ∃ n next, n ≤ cost x ∧ rel next (step (pre.foldl step initial) x) ∧
        Eval callback n
          (RecordPrograms.state p base false true false tail (encode x).reverse)
          (RecordPrograms.state p next false true false tail [])

private theorem budget_eq {A : Type} (encode : A → List Bool) (cost : A → Nat)
    (xs : List A) : IndexedRecordTraversal.budget encode cost xs = budget encode cost xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [IndexedRecordTraversal.budget,MeasuredPolynomialFold.budget,ih]

theorem loop_eval {r s : Nat} {A C : Type}
    (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (encode : A → List Bool) (step : C → A → C)
    (rel : MeasuredPolynomialFold.State r s → C → Prop) (cost : A → Nat)
    (items : List A) (initial : C)
    (h : PrefixContract p callback encode step rel cost items initial)
    (pre remaining : List A) (hsplit : items = pre ++ remaining)
    (suffix : List Bool) (base : MeasuredPolynomialFold.State r s)
    (ha : rel base (pre.foldl step initial)) :
    ∃ n next, n ≤ 1+budget encode cost remaining ∧
      rel next (items.foldl step initial) ∧
      Eval (RecordPrograms.loop p callback) n
        (RecordPrograms.afterTag p base (remaining.map encode) suffix)
        (RecordPrograms.state p next false true false suffix []) := by
  let invariant (todo : List A) (d : MeasuredPolynomialFold.State r s) : Prop :=
    ∃ done, items = done ++ todo ∧ rel d (done.foldl step initial)
  have hc : IndexedRecordTraversal.Contract p callback encode cost invariant suffix := by
    intro x rest d hd
    obtain ⟨done,hs,hr⟩ := hd
    obtain ⟨n,next,hn,hrel,he⟩ := h done x rest hs d
      (encodeRecords (rest.map encode) ++ suffix) hr
    refine ⟨n,next,hn,⟨done++[x],?_,?_⟩,he⟩
    · simpa [List.append_assoc] using hs
    · simpa [List.foldl_append] using hrel
  obtain ⟨n,next,hn,hnext,he⟩ :=
    IndexedRecordTraversal.loop_run p callback encode cost invariant suffix hc
      remaining base ⟨pre,hsplit,ha⟩
  obtain ⟨done,hd,hr⟩ := hnext
  have hd' : items = done := by simpa using hd
  refine ⟨n,next,?_,?_,he⟩
  · simpa only [budget_eq encode cost remaining] using hn
  · rw [hd']; exact hr

theorem iterate_eval {r s : Nat} {A C : Type}
    (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (encode : A → List Bool) (step : C → A → C)
    (rel : MeasuredPolynomialFold.State r s → C → Prop) (cost : A → Nat)
    (items : List A) (initial : C)
    (h : PrefixContract p callback encode step rel cost items initial)
    (suffix : List Bool) (base : MeasuredPolynomialFold.State r s) (ha : rel base initial)
    (v pr f : Bool) :
    ∃ n next, n ≤ 3+budget encode cost items ∧ rel next (items.foldl step initial) ∧
      Eval (RecordPrograms.iterate p callback) n
        (RecordPrograms.state p base v pr f (encodeRecords (items.map encode) ++ suffix) [])
        (RecordPrograms.state p next false true false suffix []) := by
  obtain ⟨n,next,hn,hnext,hloop⟩ :=
    loop_eval p callback encode step rel cost items initial h [] items rfl suffix base ha
  refine ⟨1+(1+n),next,by omega,hnext,?_⟩
  exact Eval.seq (RecordPrograms.set_found_eval p base v pr f false _ [])
    (Eval.seq (RecordPrograms.pop_list_eval p base (items.map encode) suffix v pr) hloop)

#print axioms loop_eval
#print axioms iterate_eval
end GIR.Complexity.OrderedPolynomialFold
