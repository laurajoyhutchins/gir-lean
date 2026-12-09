import GIR.Complexity.Machine.ProducerUnaryRepeat
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! Physical archive construction from runtime words. The existing qualified
stack-copy routine is linked as a fixed command, rather than treating
copying a unary radix as a unit-cost semantic operation. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram

def copyWord {r s : Nat} (p : Ports r s) (src dst tmp : Fin s) : Cmd r s :=
  .call (StackRoutines.copyProgram src dst tmp p.value p.present)

def copyWordResult {r s : Nat} (p : Ports r s) (src dst : Fin s) (d : State r s) : State r s :=
  ⟨readRegs d.regs p.value p.present none, StackRoutines.copyStacks src dst d.stacks⟩

theorem copyWord_eval {r s : Nat} (p : Ports r s) (src dst tmp : Fin s)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (hvp : p.value ≠ p.present)
    (d : State r s) (htmp : d.stacks tmp = []) :
    Eval (copyWord p src dst tmp) (7*(d.stacks src).length+5) d (copyWordResult p src dst d) :=
  .call _ (ListRegisterProgram.copy_run src dst tmp p.value p.present hsd hst htd hvp d.regs d.stacks htmp)

theorem copyWord_stack_frame {r s : Nat} (p : Ports r s) (src dst i : Fin s)
    (d : State r s) (hi : i ≠ dst) :
    (copyWordResult p src dst d).stacks i = d.stacks i :=
  StackRoutines.copyStacks_frame src dst i d.stacks hi

theorem copyWord_output {r s : Nat} (p : Ports r s) (src dst : Fin s) (d : State r s) :
    (copyWordResult p src dst d).stacks dst = d.stacks src ++ d.stacks dst :=
  StackRoutines.copyStacks_dst src dst d.stacks

theorem copyWord_register_frame {r s : Nat} (p : Ports r s) (src dst : Fin s)
    (d : State r s) (i : Fin r) (hv : i ≠ p.value) (hp : i ≠ p.present) :
    (copyWordResult p src dst d).regs i = d.regs i :=
  StackRoutines.readRegs_frame d.regs p.value p.present i none hv hp

/-- Copy a runtime word once per unary key. Count stack is consumed; the
source, temporary, and every unrelated stack are preserved. -/
def repeatWord {r s : Nat} (p : Ports r s) (tmp : Fin s) : Cmd r s :=
  repeatUnary p (copyWord p p.budget p.path tmp)

def RepeatWordRep {r s : Nat} (p : Ports r s) (tmp : Fin s)
    (initial : State r s) (word out : List Bool) (d : State r s) : Prop :=
  d.stacks p.budget = word ∧ d.stacks p.path = out ∧ d.stacks tmp = [] ∧
  (∀ i, i ≠ p.remaining → i ≠ p.path → d.stacks i = initial.stacks i) ∧
  (∀ i, i ≠ p.value → i ≠ p.present → d.regs i = initial.regs i)

theorem repeatWord_eval {r s : Nat} (p : Ports r s) (v : Valid p) (tmp : Fin s)
    (htr : tmp ≠ p.remaining) (htb : tmp ≠ p.budget) (htp : tmp ≠ p.path)
    (n : Nat) (word out : List Bool) (d : State r s)
    (hn : d.stacks p.remaining = List.replicate n true)
    (hw : d.stacks p.budget = word) (ho : d.stacks p.path = out)
    (ht : d.stacks tmp = []) :
    ∃ t next, t ≤ n*(7*word.length+7)+2 ∧ Eval (repeatWord p tmp) t d next ∧
      next.stacks p.remaining = [] ∧
      RepeatWordRep p tmp d word (repeatApply (word ++ ·) n out) next := by
  let A := RepeatWordRep p tmp d word
  have stable : RepeatStable p A := by
    intro z a b hr hs ha
    rcases ha with ⟨ha,hz,hTmp,hf,hreg⟩
    exact ⟨(hs p.budget v.rb.symm).trans ha,(hs p.path v.rp.symm).trans hz,
      (hs tmp htr).trans hTmp,fun i hi hj => (hs i hi).trans (hf i hi hj),
      fun i hi hj => (hr i hi hj).trans (hreg i hi hj)⟩
  have step : ∀ k z a, a.stacks p.remaining = List.replicate k true → A z a →
      ∃ t next, t ≤ 7*word.length+5 ∧ Eval (copyWord p p.budget p.path tmp) t a next ∧
        next.stacks p.remaining = List.replicate k true ∧ A (word++z) next := by
    intro k z a hk ha
    rcases ha with ⟨ha,hz,hTmp,hf,hreg⟩
    let b := copyWordResult p p.budget p.path a
    have he := copyWord_eval p p.budget p.path tmp v.bp htb.symm htp v.vp a hTmp
    rw [ha] at he
    refine ⟨_,b,le_rfl,he,?_,?_,?_,?_,?_,?_⟩
    · exact (copyWord_stack_frame p _ _ _ a v.rp).trans hk
    · exact (copyWord_stack_frame p _ _ _ a v.bp).trans ha
    · rw [copyWord_output,ha,hz]
    · exact (copyWord_stack_frame p _ _ _ a htp).trans hTmp
    · intro i hi hj
      exact (copyWord_stack_frame p _ _ _ a hj).trans (hf i hi hj)
    · intro i hi hj
      exact (copyWord_register_frame p _ _ a i hi hj).trans (hreg i hi hj)
  obtain ⟨t,next,hcost,he,_,hcount,hres⟩ :=
    repeatUnary_eval p v.vp (copyWord p p.budget p.path tmp) (word ++ ·) A stable
      (7*word.length+5) step n out d hn ⟨hw,ho,ht,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  exact ⟨t,next,by omega,he,hcount,hres⟩

theorem repeatRadix_words (m n : Nat) (out : List Bool) :
    repeatApply (radixWord m ++ ·) n out = radixWords (List.replicate n m) ++ out := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih =>
    rw [repeatApply,ih]
    have h : radixWords (List.replicate n m) ++ radixWord m =
        radixWords (List.replicate (n+1) m) := by
      rw [List.replicate_succ',radixWords,List.flatMap_append]
      rfl
    rw [← List.append_assoc,h]

/-- Physical construction of one block's entire key-indexed advice segment.
The block's one radix word is copied, not the Cartesian product of keys. -/
theorem repeatRadix_eval {r s : Nat} (p : Ports r s) (v : Valid p) (tmp : Fin s)
    (htr : tmp ≠ p.remaining) (htb : tmp ≠ p.budget) (htp : tmp ≠ p.path)
    (m n : Nat) (out : List Bool) (d : State r s)
    (hn : d.stacks p.remaining = List.replicate n true)
    (hw : d.stacks p.budget = radixWord m) (ho : d.stacks p.path = out)
    (ht : d.stacks tmp = []) :
    ∃ t next, t ≤ n*(7*(m+1)+7)+2 ∧ Eval (repeatWord p tmp) t d next ∧
      next.stacks p.remaining = [] ∧
      RepeatWordRep p tmp d (radixWord m) (radixWords (List.replicate n m) ++ out) next := by
  obtain ⟨t,next,hcost,he,hcount,hres⟩ :=
    repeatWord_eval p v tmp htr htb htp n (radixWord m) out d hn hw ho ht
  rw [repeatRadix_words] at hres
  simpa [radixWord] using And.intro hcost (And.intro he (And.intro hcount hres)) |> fun h => ⟨t,next,h⟩

#print axioms copyWord_eval
#print axioms repeatWord_eval
#print axioms repeatRadix_words
#print axioms repeatRadix_eval
end GIR.Complexity.ProducerControl
