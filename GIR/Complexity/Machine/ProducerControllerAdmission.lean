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
        simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,Function.update_same,Function.update_noteq,v.rb.symm,hb,radixWords])
    · exact (copyWord_stack_frame p src p.remaining p.path b v.rp.symm).trans (by
        simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,Function.update_same,Function.update_noteq,v.rp.symm,hp,radixWords])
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

/-- Release a completed controller before admitting a different width.
The three words are cleared by real calls, including their empty reads
and halt transitions. Enclosing controller and arithmetic ports survive. -/
def clearController {r s : Nat} (p : Ports r s) : Cmd r s :=
  .seq (.call (StackRoutines.clearProgram p.remaining p.value p.present))
    (.seq (.call (StackRoutines.clearProgram p.budget p.value p.present))
      (.call (StackRoutines.clearProgram p.path p.value p.present)))

private def clearedWord {r s : Nat} (p : Ports r s) (src : Fin s) (d : State r s) : State r s :=
  ⟨readRegs d.regs p.value p.present none,StackRoutines.clearStacks src d.stacks⟩

private theorem clearedWord_eval {r s : Nat} (p : Ports r s) (src : Fin s) (d : State r s) :
    Eval (.call (StackRoutines.clearProgram src p.value p.present))
      (2*(d.stacks src).length+3) d (clearedWord p src d) :=
  .call _ (ListRegisterProgram.clear_run src p.value p.present d.regs d.stacks)

private theorem clearedWord_stack {r s : Nat} (p : Ports r s) (src i : Fin s)
    (d : State r s) (h : i ≠ src) : (clearedWord p src d).stacks i = d.stacks i :=
  StackRoutines.clearStacks_frame src i d.stacks h

private theorem clearedWord_empty {r s : Nat} (p : Ports r s) (src : Fin s) (d : State r s) :
    (clearedWord p src d).stacks src = [] :=
  StackRoutines.clearStacks_src src d.stacks

private theorem clearedWord_outside {r s : Nat} (p : Ports r s) (src : Fin s)
    (d : State r s) (h : src = p.remaining ∨ src = p.budget ∨ src = p.path) :
    Outside p d (clearedWord p src d) := by
  constructor
  · intro i hv hp _ _
    exact StackRoutines.readRegs_frame d.regs p.value p.present i none hv hp
  · intro i hn hb hp
    apply clearedWord_stack
    rcases h with hr|hr|hr
    · simpa only [hr] using hn
    · simpa only [hr] using hb
    · simpa only [hr] using hp

theorem clearController_eval {r s : Nat} (p : Ports r s) (v : Valid p) (d : State r s) :
    ∃ next, Eval (clearController p)
      (2*((d.stacks p.remaining).length+(d.stacks p.budget).length+
        (d.stacks p.path).length)+9) d next ∧
      next.stacks p.remaining = [] ∧ next.stacks p.budget = [] ∧
      next.stacks p.path = [] ∧ Outside p d next := by
  let a := clearedWord p p.remaining d
  let b := clearedWord p p.budget a
  let next := clearedWord p p.path b
  have h1 := clearedWord_eval p p.remaining d
  have h2 := clearedWord_eval p p.budget a
  have h3 := clearedWord_eval p p.path b
  have hb : a.stacks p.budget = d.stacks p.budget :=
    clearedWord_stack p p.remaining p.budget d v.rb.symm
  have hp : b.stacks p.path = d.stacks p.path :=
    (clearedWord_stack p p.budget p.path a v.bp.symm).trans
      (clearedWord_stack p p.remaining p.path d v.rp.symm)
  rw [hb] at h2
  rw [hp] at h3
  have h := h1.seq (h2.seq h3)
  have hcost : (2*(d.stacks p.remaining).length+3)+
      ((2*(d.stacks p.budget).length+3)+(2*(d.stacks p.path).length+3)) =
      2*((d.stacks p.remaining).length+(d.stacks p.budget).length+
        (d.stacks p.path).length)+9 := by omega
  rw [hcost] at h
  refine ⟨next,h,?_,?_,clearedWord_empty p p.path b,?_⟩
  · exact (clearedWord_stack p p.path p.remaining b v.rp).trans
      ((clearedWord_stack p p.budget p.remaining a v.rb).trans (clearedWord_empty p p.remaining d))
  · exact (clearedWord_stack p p.path p.budget b v.bp).trans (clearedWord_empty p p.budget a)
  · exact (clearedWord_outside p p.remaining d (Or.inl rfl)).trans
      ((clearedWord_outside p p.budget a (Or.inr (Or.inl rfl))).trans
        (clearedWord_outside p p.path b (Or.inr (Or.inr rfl))))

/-- Readmit a mixed-radix controller after a previous invocation. The
old cursor words are actually cleared, then the new runtime archive is
copied without consuming its source. This is precisely the two existing
commands, not an additional traversal or a semantic state reset. -/
theorem clear_loadChoices_eval {r s : Nat} (p : Ports r s) (v : Valid p)
    (src tmp : Fin s) (hsr : src ≠ p.remaining) (hsb : src ≠ p.budget)
    (hsp : src ≠ p.path) (hst : src ≠ tmp)
    (htr : tmp ≠ p.remaining) (htb : tmp ≠ p.budget) (htp : tmp ≠ p.path)
    (ds : List Nat) (A : β → State r s → Prop) (stable : Stable p A) (z : β)
    (d : State r s) (hs : d.stacks src = radixWords ds)
    (ht : d.stacks tmp = []) (ha : A z d) :
    ∃ next, Eval (.seq (clearController p) (loadChoices p src tmp))
        (2*((d.stacks p.remaining).length+(d.stacks p.budget).length+
          (d.stacks p.path).length)+9+(7*(ds.sum+ds.length)+5)) d next ∧
      ChoiceReady p A ds z next ∧ next.stacks src = radixWords ds ∧
      next.stacks tmp = [] ∧ Outside p d next := by
  obtain ⟨a,he,hr,hb,hp,ho⟩ := clearController_eval p v d
  have hs' := (ho.2 src hsr hsb hsp).trans hs
  have ht' := (ho.2 tmp htr htb htp).trans ht
  have ha' := stable z d a ho ha
  obtain ⟨next,hf,hready,hsrc,htmp,hout⟩ := loadChoices_eval p v src tmp
    hsr hst htr ds A stable z a hs' hr hb hp ht' ha'
  exact ⟨next,he.seq hf,hready,hsrc,htmp,ho.trans hout⟩

#print axioms clear_loadChoices_eval

/-- Reseed a completed assignment controller at a new cluster width.
The old width words are explicitly charged and consumed. -/
def reloadAssignments {r s : Nat} (p : Ports r s) (src tmp : Fin s) : Cmd r s :=
  .seq (clearController p) (loadAssignments p src tmp)

theorem reloadAssignments_eval {r s : Nat} (p : Ports r s) (v : Valid p)
    (src tmp : Fin s) (hsr : src ≠ p.remaining) (hsb : src ≠ p.budget)
    (hsp : src ≠ p.path) (hst : src ≠ tmp)
    (htr : tmp ≠ p.remaining) (htb : tmp ≠ p.budget) (htp : tmp ≠ p.path)
    (old n : Nat) (A : β → State r s → Prop) (stable : Stable p A) (z : β)
    (d : State r s) (hs : d.stacks src = List.replicate n true)
    (hn : d.stacks p.remaining = List.replicate old true)
    (hb : d.stacks p.budget = List.replicate old true)
    (hp : d.stacks p.path = []) (ht : d.stacks tmp = []) (ha : A z d) :
    ∃ next, Eval (reloadAssignments p src tmp) (4*old+14*n+19) d next ∧
      MaskReady p A n n z next ∧ next.stacks src = List.replicate n true ∧
      next.stacks tmp = [] ∧ Outside p d next := by
  obtain ⟨a,he,hr,hb',hp',ho⟩ := clearController_eval p v d
  have hs' := (ho.2 src hsr hsb hsp).trans hs
  have ht' := (ho.2 tmp htr htb htp).trans ht
  have ha' := stable z d a ho ha
  obtain ⟨next,hf,hready,hsrc,htmp,hout⟩ := loadAssignments_eval p v src tmp
    hsr hsb hst htr htb n A stable z a hs' hr hb' hp' ht' ha'
  simp only [hn,hb,hp,List.length_replicate,List.length_nil] at he
  have hh := he.seq hf
  have hcost : 2*(old+old+0)+9+(14*n+10) = 4*old+14*n+19 := by omega
  rw [hcost] at hh
  exact ⟨next,hh,hready,hsrc,htmp,ho.trans hout⟩

#print axioms clearController_eval
#print axioms reloadAssignments_eval
end GIR.Complexity.ProducerControl
