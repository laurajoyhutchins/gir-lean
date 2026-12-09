import GIR.Complexity.Machine.InnerFoldContract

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
  induction remaining generalizing pre base with
  | nil =>
    refine ⟨1,base,by simp [budget],?_,?_⟩
    · rw [hsplit,List.append_nil]
      exact ha
    · apply Eval.while_false
      simp [RecordPrograms.afterTag]
  | cons x xs ih =>
    let tail := encodeRecords (xs.map encode) ++ suffix
    obtain ⟨n,middle,hn,hm,hcb⟩ := h pre x xs hsplit base tail ha
    have hread : Eval (RecordPrograms.reader p) (6*(encode x).length+4)
        (RecordPrograms.afterTag p base ((x::xs).map encode) suffix)
        (RecordPrograms.state p base false true false tail (encode x).reverse) := by
      simpa [RecordPrograms.afterTag,tail] using
        RecordPrograms.reader_eval p base (encode x) tail [] true true false
    have hbranch : Eval
        (.ite p.found (RecordPrograms.atom (.set p.tag false))
          (RecordPrograms.atom (.pop p.source p.tag p.present))) 2
        (RecordPrograms.state p middle false true false tail [])
        (RecordPrograms.afterTag p middle (xs.map encode) suffix) := by
      apply Eval.ite_false (by simp)
      exact RecordPrograms.pop_list_eval p middle (xs.map encode) suffix false true
    have hsplit' : items = (pre++[x])++xs := by
      simpa [List.append_assoc] using hsplit
    have hm' : rel middle ((pre++[x]).foldl step initial) := by
      simpa [List.foldl_append] using hm
    obtain ⟨m,next,hmb,hnext,hloop⟩ := ih (pre++[x]) hsplit' middle hm'
    have hguard : (RecordPrograms.afterTag p base ((x::xs).map encode) suffix).regs p.tag = true := by
      simp [RecordPrograms.afterTag]
    refine ⟨(6*(encode x).length+4+(n+2))+m+1,next,?_,hnext,?_⟩
    · simp only [budget]
      omega
    · exact Eval.while_true hguard (hread.seq (hcb.seq hbranch)) hloop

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
