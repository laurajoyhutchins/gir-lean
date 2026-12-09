import GIR.Complexity.Machine.ProducerControlBridge

namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls

/-- Repeat a fixed service once per physical unary mark. The final empty
read exits. The service must restore the remaining count. -/
def repeatBody {r s : Nat} (p : Ports r s) (service : Cmd r s) : Cmd r s :=
  .seq service (atom (.pop p.remaining p.value p.present))

def repeatLoop {r s : Nat} (p : Ports r s) (service : Cmd r s) : Cmd r s :=
  .while p.present (repeatBody p service)

def repeatUnary {r s : Nat} (p : Ports r s) (service : Cmd r s) : Cmd r s :=
  .seq (atom (.pop p.remaining p.value p.present)) (repeatLoop p service)

private theorem archive_atom_eval {r s : Nat} (a : StructuredProgram.Atom r s) (d : State r s) :
    Eval (atom a) 1 d (a.eval d) := .base (.atom _ _)

/-- The flag is set by the physical pop, not a semantic loop guard.
The accumulator invariant excludes the two read registers and counter. -/
def RepeatStable {r s : Nat} (p : Ports r s) (A : β → State r s → Prop) : Prop :=
  ∀ z a b,
    (∀ i, i ≠ p.value → i ≠ p.present → b.regs i = a.regs i) →
    (∀ i, i ≠ p.remaining → b.stacks i = a.stacks i) → A z a → A z b

theorem repeatPop_eval {r s : Nat} (p : Ports r s) (hv : p.value ≠ p.present)
    (A : β → State r s → Prop) (stable : RepeatStable p A) (n : Nat) (z : β)
    (d : State r s) (hn : d.stacks p.remaining = List.replicate n true) (ha : A z d) :
    ∃ next, Eval (atom (.pop p.remaining p.value p.present)) 1 d next ∧
      next.regs p.present = decide (0 < n) ∧
      next.stacks p.remaining = List.replicate (n-1) true ∧ A z next := by
  let next := (StructuredProgram.Atom.pop p.remaining p.value p.present).eval d
  refine ⟨next,archive_atom_eval _ _,?_,?_,?_⟩
  · cases n <;> simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,List.replicate_succ,Function.update_same,Function.update_noteq,Ne.symm, *]
  · cases n <;> simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,List.replicate_succ,Function.update_same,Function.update_noteq,Ne.symm, *]
  · apply stable z d next _ _ ha
    · intro i h1 h2
      simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,Function.update_same,Function.update_noteq,Ne.symm, *]
    · intro i hi
      simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,Function.update_same,Function.update_noteq,Ne.symm, *]

def repeatApply (f : β → β) : Nat → β → β
  | 0,z => z
  | n+1,z => repeatApply f n (f z)

theorem repeatLoop_eval {r s : Nat} (p : Ports r s) (hv : p.value ≠ p.present)
    (service : Cmd r s) (f : β → β) (A : β → State r s → Prop) (stable : RepeatStable p A)
    (B : Nat) (step : ∀ n z d, d.stacks p.remaining = List.replicate n true → A z d →
      ∃ t next, t ≤ B ∧ Eval service t d next ∧ next.stacks p.remaining = List.replicate n true ∧ A (f z) next)
    (n : Nat) (z : β) (d : State r s)
    (hg : d.regs p.present = decide (0 < n))
    (hn : d.stacks p.remaining = List.replicate (n-1) true) (ha : A z d) :
    ∃ t next, t ≤ n*(B+2)+1 ∧ Eval (repeatLoop p service) t d next ∧
      next.regs p.present = false ∧ next.stacks p.remaining = [] ∧ A (repeatApply f n z) next := by
  induction n generalizing z d with
  | zero =>
    have hg' : d.regs p.present = false := by simpa using hg
    exact ⟨1,d,by simp,.while_false hg',hg',by simpa using hn,ha⟩
  | succ n ih =>
    have hg' : d.regs p.present = true := by simpa using hg
    have hn' : d.stacks p.remaining = List.replicate n true := by simpa using hn
    obtain ⟨u,m,hu,he,hm,hA⟩ := step n z d hn' ha
    obtain ⟨q,hp,hgq,hnq,haq⟩ := repeatPop_eval p hv A stable n (f z) m hm hA
    obtain ⟨v,next,hv',hr,hgf,hn',ha'⟩ := ih (f z) q hgq hnq haq
    refine ⟨u+1+v+1,next,?_,.while_true hg' (.seq he hp) hr,hgf,hn',?_⟩
    · rw [Nat.succ_mul]; omega
    · simpa [repeatApply] using ha'

theorem repeatUnary_eval {r s : Nat} (p : Ports r s) (hv : p.value ≠ p.present)
    (service : Cmd r s) (f : β → β) (A : β → State r s → Prop) (stable : RepeatStable p A)
    (B : Nat) (step : ∀ n z d, d.stacks p.remaining = List.replicate n true → A z d →
      ∃ t next, t ≤ B ∧ Eval service t d next ∧ next.stacks p.remaining = List.replicate n true ∧ A (f z) next)
    (n : Nat) (z : β) (d : State r s)
    (hn : d.stacks p.remaining = List.replicate n true) (ha : A z d) :
    ∃ t next, t ≤ n*(B+2)+2 ∧ Eval (repeatUnary p service) t d next ∧
      next.regs p.present = false ∧ next.stacks p.remaining = [] ∧ A (repeatApply f n z) next := by
  obtain ⟨m,hp,hg,hm,hA⟩ := repeatPop_eval p hv A stable n z d hn ha
  obtain ⟨u,next,hu,he,hg',hn',ha'⟩ := repeatLoop_eval p hv service f A stable B step n z m hg hm hA
  exact ⟨1+u,next,by omega,.seq hp he,hg',hn',ha'⟩

#print axioms repeatLoop_eval
#print axioms repeatUnary_eval
end GIR.Complexity.ProducerControl
