import GIR.Complexity.Machine.ProducerArchiveCopy
import GIR.Complexity.Machine.ProducerFrameComposition

/-! Fixed physical controller admission from runtime archives. The
archive inputs are preserved, scratch is restored, and the controllers
are ready without any semantic state assignment. This works with the
convergence layout's intentional arithmetic/controller shared ports. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram

private theorem copyRemaining_outside {r s : Nat} (p : Ports r s)
    (src : Fin s) (d : State r s) :
    Outside p d (copyWordResult p src p.remaining d) := by
  constructor
  · intro i hv hp _ _
    exact copyWord_register_frame p src p.remaining d i hv hp
  · intro i hn _ _
    exact copyWord_stack_frame p src p.remaining i d hn

private theorem copyBudget_outside {r s : Nat} (p : Ports r s)
    (src : Fin s) (d : State r s) :
    Outside p d (copyWordResult p src p.budget d) := by
  constructor
  · intro i hv hp _ _
    exact copyWord_register_frame p src p.budget d i hv hp
  · intro i _ hc _
    exact copyWord_stack_frame p src p.budget i d hc

/-- Load an ordered, unary-delimited archive, preserving its source and
the outer accumulator representation. The budget/path are initially empty. -/
def loadChoices {r s : Nat} (p : Ports r s) (src tmp : Fin s) : Cmd r s :=
  copyWord p src p.remaining tmp

theorem loadChoices_eval {r s : Nat} (p : Ports r s) (v : Valid p)
    (src tmp : Fin s) (hsr : src ≠ p.remaining) (hst : src ≠ tmp)
    (htr : tmp ≠ p.remaining) (ds : List Nat)
    (A : β → State r s → Prop) (stable : Stable p A) (z : β) (d : State r s)
    (hs : d.stacks src = radixWords ds)
    (hn : d.stacks p.remaining = []) (hb : d.stacks p.budget = [])
    (hp : d.stacks p.path = []) (ht : d.stacks tmp = []) (ha : A z d) :
    ∃ next, Eval (loadChoices p src tmp) (7*(ds.sum+ds.length)+5) d next ∧
      ChoiceReady p A ds z next ∧ next.stacks src = radixWords ds ∧
      next.stacks tmp = [] ∧ Outside p d next := by
  let next := copyWordResult p src p.remaining d
  have he := copyWord_eval p src p.remaining tmp hsr hst htr v.vp d ht
  rw [hs,radixWords_length] at he
  have ho := copyRemaining_outside p src d
  refine ⟨next,he,?_,?_,?_,ho⟩
  · refine ⟨next.regs p.down,next.regs p.running,rfl,rfl,?_,?_,?_,stable z d next ho ha⟩
    · rw [copyWord_output,hs,hn,List.append_nil]
    · exact (copyWord_stack_frame p src p.remaining p.budget d v.rb.symm).trans hb
    · exact (copyWord_stack_frame p src p.remaining p.path d v.rp.symm).trans hp
  · exact (copyWord_stack_frame p src p.remaining src d hsr).trans hs
  · exact (copyWord_stack_frame p src p.remaining tmp d htr).trans ht

/-- Load a singleton radix from a unary number, without assuming the
delimiter is already present on the source. Used for axis/color loops. -/
def loadSingleton {r s : Nat} (p : Ports r s) (src tmp : Fin s) : Cmd r s :=
  .seq (atom (.set p.value false))
    (.seq (atom (.push p.remaining p.value)) (loadChoices p src tmp))

set_option maxHeartbeats 1000000 in
theorem loadSingleton_eval {r s : Nat} (p : Ports r s) (v : Valid p)
    (src tmp : Fin s) (hsr : src ≠ p.remaining) (hst : src ≠ tmp)
    (htr : tmp ≠ p.remaining) (n : Nat)
    (A : β → State r s → Prop) (stable : Stable p A) (z : β) (d : State r s)
    (hs : d.stacks src = List.replicate n true)
    (hn : d.stacks p.remaining = []) (hb : d.stacks p.budget = [])
    (hp : d.stacks p.path = []) (ht : d.stacks tmp = []) (ha : A z d) :
    ∃ next, Eval (loadSingleton p src tmp) (7*n+7) d next ∧
      ChoiceReady p A [n] z next ∧ next.stacks src = List.replicate n true ∧
      next.stacks tmp = [] ∧ Outside p d next := by
  let a := (StructuredProgram.Atom.set p.value false).eval d
  let b := (StructuredProgram.Atom.push p.remaining p.value).eval a
  have hset : Eval (atom (.set p.value false)) 1 d a := .base (.atom _ _)
  have hpush : Eval (atom (.push p.remaining p.value)) 1 a b := .base (.atom _ _)
  have hbn : b.stacks p.remaining = [false] := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,Function.update_same,Function.update_noteq,hn]
  have hf : Outside p d b := by
    constructor
    · intro i hv hpr hd hr
      simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,Function.update_same,Function.update_noteq,hv]
    · intro i hnr hbr hpa
      simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,Function.update_same,Function.update_noteq,hnr]
  have hbs : b.stacks src = List.replicate n true := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,Function.update_same,Function.update_noteq,hsr,hs]
  have hbt : b.stacks tmp = [] := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,Function.update_same,Function.update_noteq,htr,ht]
  let next := copyWordResult p src p.remaining b
  have hc := copyWord_eval p src p.remaining tmp hsr hst htr v.vp b hbt
  rw [hbs,List.length_replicate] at hc
  have ho := copyRemaining_outside p src b
  have hframe := hf.trans ho
  have htrace := Eval.seq hset (Eval.seq hpush hc)
  have hcost : 1+(1+(7*n+5)) = 7*n+7 := by omega
  rw [hcost] at htrace
  refine ⟨next,htrace,?_,?_,?_,hframe⟩
  · refine ⟨next.regs p.down,next.regs p.running,rfl,rfl,?_,?_,?_,stable z d next hframe ha⟩
    · rw [copyWord_output,hbs,hbn]
      simp [radixWords,radixWord]
    · exact (copyWord_stack_frame p src p.remaining p.budget b v.rb.symm).trans (by
        simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,Function.update_same,Function.update_noteq,v.rb.symm,hb])
    · exact (copyWord_stack_frame p src p.remaining p.path b v.rp.symm).trans (by
        simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,Function.update_same,Function.update_noteq,v.rp.symm,hp])
  · exact (copyWord_stack_frame p src p.remaining src b hsr).trans hbs
  · exact (copyWord_stack_frame p src p.remaining tmp b htr).trans hbt

/-- Load the unary width and allowance from two runtime archives. They
may be the same source, which is the assignment-controller case. -/
def loadMasks {r s : Nat} (p : Ports r s) (width allowance tmp : Fin s) : Cmd r s :=
  .seq (copyWord p width p.remaining tmp) (copyWord p allowance p.budget tmp)

theorem loadMasks_eval {r s : Nat} (p : Ports r s) (v : Valid p)
    (width allowance tmp : Fin s)
    (hwr : width ≠ p.remaining) (hwb : width ≠ p.budget)
    (har : allowance ≠ p.remaining) (hab : allowance ≠ p.budget)
    (hwt : width ≠ tmp) (hat : allowance ≠ tmp)
    (htr : tmp ≠ p.remaining) (htb : tmp ≠ p.budget)
    (n cap : Nat) (A : β → State r s → Prop) (stable : Stable p A) (z : β) (d : State r s)
    (hw : d.stacks width = List.replicate n true)
    (hc : d.stacks allowance = List.replicate cap true)
    (hn : d.stacks p.remaining = []) (hb : d.stacks p.budget = [])
    (hp : d.stacks p.path = []) (ht : d.stacks tmp = []) (ha : A z d) :
    ∃ next, Eval (loadMasks p width allowance tmp) (7*n+5+(7*cap+5)) d next ∧
      MaskReady p A n cap z next ∧ next.stacks width = List.replicate n true ∧
      next.stacks allowance = List.replicate cap true ∧ next.stacks tmp = [] ∧ Outside p d next := by
  let a := copyWordResult p width p.remaining d
  let next := copyWordResult p allowance p.budget a
  have he := copyWord_eval p width p.remaining tmp hwr hwt htr v.vp d ht
  rw [hw,List.length_replicate] at he
  have haTmp : a.stacks tmp = [] := (copyWord_stack_frame p width p.remaining tmp d htr).trans ht
  have haCap : a.stacks allowance = List.replicate cap true :=
    (copyWord_stack_frame p width p.remaining allowance d har).trans hc
  have hf := copyWord_eval p allowance p.budget tmp hab hat htb v.vp a haTmp
  rw [haCap,List.length_replicate] at hf
  have hout := (copyRemaining_outside p width d).trans (copyBudget_outside p allowance a)
  have haWidth : a.stacks p.remaining = List.replicate n true := by
    change (copyWordResult p width p.remaining d).stacks p.remaining = _
    rw [copyWord_output,hw,hn,List.append_nil]
  have haBudget : a.stacks p.budget = [] :=
    (copyWord_stack_frame p width p.remaining p.budget d v.rb.symm).trans hb
  refine ⟨next,he.seq hf,?_,?_,?_,?_,hout⟩
  · refine ⟨next.regs p.down,next.regs p.running,rfl,rfl,?_,?_,?_,stable z d next hout ha⟩
    · exact (copyWord_stack_frame p allowance p.budget p.remaining a v.rb).trans haWidth
    · rw [copyWord_output,haCap,haBudget,List.append_nil]
    · exact (copyWord_stack_frame p allowance p.budget p.path a v.bp.symm).trans
        ((copyWord_stack_frame p width p.remaining p.path d v.rp.symm).trans hp)
  · exact (copyWord_stack_frame p allowance p.budget width a hwb).trans
      ((copyWord_stack_frame p width p.remaining width d hwr).trans hw)
  · exact (copyWord_stack_frame p allowance p.budget allowance a hab).trans haCap
  · exact (copyWord_stack_frame p allowance p.budget tmp a htb).trans haTmp

/-- Both assignment bounds are loaded from the same actual local width. -/
def loadAssignments {r s : Nat} (p : Ports r s) (width tmp : Fin s) : Cmd r s :=
  loadMasks p width width tmp

theorem loadAssignments_eval {r s : Nat} (p : Ports r s) (v : Valid p)
    (width tmp : Fin s) (hwr : width ≠ p.remaining) (hwb : width ≠ p.budget)
    (hwt : width ≠ tmp) (htr : tmp ≠ p.remaining) (htb : tmp ≠ p.budget)
    (n : Nat) (A : β → State r s → Prop) (stable : Stable p A) (z : β) (d : State r s)
    (hw : d.stacks width = List.replicate n true)
    (hn : d.stacks p.remaining = []) (hb : d.stacks p.budget = [])
    (hp : d.stacks p.path = []) (ht : d.stacks tmp = []) (ha : A z d) :
    ∃ next, Eval (loadAssignments p width tmp) (14*n+10) d next ∧
      MaskReady p A n n z next ∧ next.stacks width = List.replicate n true ∧
      next.stacks tmp = [] ∧ Outside p d next := by
  obtain ⟨next,he,hr,hw',_,ht',ho⟩ := loadMasks_eval p v width width tmp
    hwr hwb hwr hwb hwt hwt htr htb n n A stable z d hw hw hn hb hp ht ha
  rw [show 7*n+5+(7*n+5) = 14*n+10 by omega] at he
  exact ⟨next,he,hr,hw',ht',ho⟩

#print axioms loadChoices_eval
#print axioms loadSingleton_eval
#print axioms loadMasks_eval
#print axioms loadAssignments_eval
end GIR.Complexity.ProducerControl
