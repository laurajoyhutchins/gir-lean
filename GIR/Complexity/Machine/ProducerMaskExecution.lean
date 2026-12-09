import GIR.Complexity.Machine.ProducerControlMeasured

/-! Measured physical mask transitions on disjoint controller ports.
Only a real, bounded leaf command remains a service premise. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls GIR.RobustRetrieval GIR.Counting

structure Valid {r s : Nat} (p : Ports r s) : Prop where
  vp : p.value ≠ p.present
  vd : p.value ≠ p.down
  vr : p.value ≠ p.running
  pd : p.present ≠ p.down
  pr : p.present ≠ p.running
  dr : p.down ≠ p.running
  rb : p.remaining ≠ p.budget
  rp : p.remaining ≠ p.path
  bp : p.budget ≠ p.path

def Outside {r s : Nat} (p : Ports r s) (a b : State r s) : Prop :=
  (∀ i, i ≠ p.value → i ≠ p.present → i ≠ p.down → i ≠ p.running → b.regs i = a.regs i) ∧
  (∀ i, i ≠ p.remaining → i ≠ p.budget → i ≠ p.path → b.stacks i = a.stacks i)

def Stable {r s : Nat} (p : Ports r s) (A : β → State r s → Prop) : Prop :=
  ∀ z a b, Outside p a b → A z a → A z b

private theorem atom_eval {r s : Nat} (a : StructuredProgram.Atom r s) (d : State r s) :
    Eval (atom a) 1 d (a.eval d) := .base (.atom _ _)
private theorem skip_eval {r s : Nat} (d : State r s) :
    Eval (.base .skip) 0 d d := .base (.skip _)

local macro "ctl_simp" : tactic => `(tactic|
  simp (config := { zetaDelta := true }) [maskStep, MaskRep, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.ofCfg, BitProgram.execInstr, BitProgram.readRegs,
    List.replicate_succ, Function.update_same, Function.update_noteq, Ne.symm, *] )

set_option maxHeartbeats 1000000 in
theorem mask_enter_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (n cap : Nat) (pre : List Bool) (z : β) (d : State r s)
    (h : MaskRep p A ⟨n+1,cap,pre,true,true,z⟩ d) :
    ∃ t next, t ≤ 10 ∧ Eval (maskBody p leaf) t d next ∧
      MaskRep p A (maskStep f ⟨n+1,cap,pre,true,true,z⟩) next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.pop p.remaining p.value p.present).eval d
  let d3 := (StructuredProgram.Atom.set p.value false).eval d1
  let d4 := (StructuredProgram.Atom.push p.path p.value).eval d3
  have hp : d1.regs p.present = true := by ctl_simp
  have he : Eval (maskBody p leaf) 5 d d4 := by
    unfold maskBody maskDown
    exact .ite_true hD (.seq (atom_eval _ _) (.seq (.ite_true hp (.seq (atom_eval _ _) (.seq (atom_eval _ _) (skip_eval _)))) (skip_eval _)))
  refine ⟨5,d4,by decide,he,?_⟩
  unfold MaskRep maskStep
  simp only [ite_true,MaskCursor.down,MaskCursor.remaining,MaskCursor.running,MaskCursor.cap,MaskCursor.path,MaskCursor.acc]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | ctl_simp)
  apply stable z d _ ?_ hA
  constructor
  · intro i hv hp hd hr
    ctl_simp
  · intro i hn hc hp
    ctl_simp

set_option maxHeartbeats 1000000 in
theorem mask_stop_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (n cap : Nat) (z : β) (d : State r s)
    (h : MaskRep p A ⟨n,cap,[],false,true,z⟩ d) :
    ∃ t next, t ≤ 10 ∧ Eval (maskBody p leaf) t d next ∧
      MaskRep p A (maskStep f ⟨n,cap,[],false,true,z⟩) next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.pop p.path p.value p.present).eval d
  let d2 := (StructuredProgram.Atom.set p.running false).eval d1
  have hp : d1.regs p.present = false := by ctl_simp
  have he : Eval (maskBody p leaf) 4 d d2 := by
    unfold maskBody maskUp
    exact .ite_false hD (.seq (atom_eval _ _) (.seq (.ite_false hp (atom_eval _ _)) (skip_eval _)))
  refine ⟨4,d2,by decide,he,?_⟩
  unfold MaskRep maskStep
  simp only [Bool.false_eq_true,ite_false,MaskCursor.down,MaskCursor.remaining,MaskCursor.running,MaskCursor.cap,MaskCursor.path,MaskCursor.acc]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | ctl_simp)
  apply stable z d _ ?_ hA
  constructor
  · intro i hv hp hd hr
    ctl_simp
  · intro i hn hc hp
    ctl_simp

set_option maxHeartbeats 1000000 in
theorem mask_return_true_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (n cap : Nat) (pre : List Bool) (z : β) (d : State r s)
    (h : MaskRep p A ⟨n,cap,true::pre,false,true,z⟩ d) :
    ∃ t next, t ≤ 10 ∧ Eval (maskBody p leaf) t d next ∧
      MaskRep p A (maskStep f ⟨n,cap,true::pre,false,true,z⟩) next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.pop p.path p.value p.present).eval d
  let d2 := (StructuredProgram.Atom.set p.value true).eval d1
  let d3 := (StructuredProgram.Atom.push p.remaining p.value).eval d2
  let d4 := (StructuredProgram.Atom.push p.budget p.value).eval d3
  have hp : d1.regs p.present = true := by ctl_simp
  have hv : d1.regs p.value = true := by ctl_simp
  have he : Eval (maskBody p leaf) 7 d d4 := by
    unfold maskBody maskUp
    exact .ite_false hD (.seq (atom_eval _ _) (.seq (.ite_true hp (.ite_true hv (.seq (.seq (atom_eval _ _) (.seq (atom_eval _ _) (skip_eval _))) (.seq (atom_eval _ _) (skip_eval _))))) (skip_eval _)))
  refine ⟨7,d4,by decide,he,?_⟩
  unfold MaskRep maskStep
  simp only [Bool.false_eq_true,ite_false,MaskCursor.down,MaskCursor.remaining,MaskCursor.running,MaskCursor.cap,MaskCursor.path,MaskCursor.acc]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | ctl_simp)
  apply stable z d _ ?_ hA
  constructor
  · intro i hv hp hd hr
    ctl_simp
  · intro i hn hc hp
    ctl_simp

set_option maxHeartbeats 1000000 in
theorem mask_return_false_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (n : Nat) (pre : List Bool) (z : β) (d : State r s)
    (h : MaskRep p A ⟨n,0,false::pre,false,true,z⟩ d) :
    ∃ t next, t ≤ 10 ∧ Eval (maskBody p leaf) t d next ∧
      MaskRep p A (maskStep f ⟨n,0,false::pre,false,true,z⟩) next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.pop p.path p.value p.present).eval d
  let d2 := (StructuredProgram.Atom.peek p.budget p.value p.present).eval d1
  let d3 := (StructuredProgram.Atom.set p.value true).eval d2
  let d4 := (StructuredProgram.Atom.push p.remaining p.value).eval d3
  have hp : d1.regs p.present = true := by ctl_simp
  have hv : d1.regs p.value = false := by ctl_simp
  have hb : d2.regs p.present = false := by ctl_simp
  have he : Eval (maskBody p leaf) 8 d d4 := by
    unfold maskBody maskUp
    exact .ite_false hD (.seq (atom_eval _ _) (.seq (.ite_true hp (.ite_false hv (.seq (atom_eval _ _) (.seq (.ite_false hb (.seq (atom_eval _ _) (.seq (atom_eval _ _) (skip_eval _)))) (skip_eval _))))) (skip_eval _)))
  refine ⟨8,d4,by decide,he,?_⟩
  unfold MaskRep maskStep
  simp only [Bool.false_eq_true,ite_false,MaskCursor.down,MaskCursor.remaining,MaskCursor.running,MaskCursor.cap,MaskCursor.path,MaskCursor.acc]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | ctl_simp)
  apply stable z d _ ?_ hA
  constructor
  · intro i hv hp hd hr
    ctl_simp
  · intro i hn hc hp
    ctl_simp

set_option maxHeartbeats 1000000 in
theorem mask_sibling_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (n cap : Nat) (pre : List Bool) (z : β) (d : State r s)
    (h : MaskRep p A ⟨n,cap+1,false::pre,false,true,z⟩ d) :
    ∃ t next, t ≤ 10 ∧ Eval (maskBody p leaf) t d next ∧
      MaskRep p A (maskStep f ⟨n,cap+1,false::pre,false,true,z⟩) next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.pop p.path p.value p.present).eval d
  let d2 := (StructuredProgram.Atom.peek p.budget p.value p.present).eval d1
  let d3 := (StructuredProgram.Atom.pop p.budget p.value p.present).eval d2
  let d4 := (StructuredProgram.Atom.set p.value true).eval d3
  let d5 := (StructuredProgram.Atom.push p.path p.value).eval d4
  let d6 := (StructuredProgram.Atom.set p.down true).eval d5
  have hp : d1.regs p.present = true := by ctl_simp
  have hv : d1.regs p.value = false := by ctl_simp
  have hb : d2.regs p.present = true := by ctl_simp
  have he : Eval (maskBody p leaf) 10 d d6 := by
    unfold maskBody maskUp
    exact .ite_false hD (.seq (atom_eval _ _) (.seq (.ite_true hp (.ite_false hv (.seq (atom_eval _ _) (.seq (.ite_true hb (.seq (atom_eval _ _) (.seq (atom_eval _ _) (.seq (atom_eval _ _) (.seq (atom_eval _ _) (skip_eval _)))))) (skip_eval _))))) (skip_eval _)))
  refine ⟨10,d6,by decide,he,?_⟩
  unfold MaskRep maskStep
  simp only [Bool.false_eq_true,ite_false,MaskCursor.down,MaskCursor.remaining,MaskCursor.running,MaskCursor.cap,MaskCursor.path,MaskCursor.acc]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | ctl_simp)
  apply stable z d _ ?_ hA
  constructor
  · intro i hv hp hd hr
    ctl_simp
  · intro i hn hc hp
    ctl_simp

/-- Reachable mask cursors preserve original width and weight allowance. -/
def MaskAdmitted (N C : Nat) (c : MaskCursor β) : Prop :=
  c.remaining+c.path.length = N ∧ c.cap+weight c.path = C

theorem maskStep_admitted (f : List Bool → β → β) (N C : Nat) (c : MaskCursor β)
    (h : MaskAdmitted N C c) : MaskAdmitted N C (maskStep f c) := by
  rcases c with ⟨n,cap,pre,down,running,z⟩
  cases down with
  | true => cases n <;> simp [MaskAdmitted,maskStep,weight] at h ⊢ <;> omega
  | false =>
    cases pre with
    | nil => simpa [MaskAdmitted,maskStep,weight] using h
    | cons b pre =>
      cases b with
      | true => simp [MaskAdmitted,maskStep,weight] at h ⊢; omega
      | false => cases cap <;> simp [MaskAdmitted,maskStep,weight] at h ⊢ <;> omega

/-- A real leaf command, with a uniform allowance and exact accumulator
    effect at a physical leaf. It frames the controller, not all machine data. -/
def MaskLeafContract {r s : Nat} (p : Ports r s) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (B N C : Nat) : Prop :=
  ∀ cap pre z d, pre.length = N → cap+weight pre = C → MaskRep p A ⟨0,cap,pre,true,true,z⟩ d →
    ∃ t next, t ≤ B ∧ Eval leaf t d next ∧
      MaskRep p A ⟨0,cap,pre,true,true,f pre.reverse z⟩ next

set_option maxHeartbeats 1000000 in
theorem mask_leaf_at_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (B cap : Nat) (pre : List Bool) (z : β)
    (contract : ∀ d, MaskRep p A ⟨0,cap,pre,true,true,z⟩ d →
      ∃ t next, t ≤ B ∧ Eval leaf t d next ∧
        MaskRep p A ⟨0,cap,pre,true,true,f pre.reverse z⟩ next)
    (d : State r s) (h : MaskRep p A ⟨0,cap,pre,true,true,z⟩ d) :
    ∃ t next, t ≤ B+10 ∧ Eval (maskBody p leaf) t d next ∧
      MaskRep p A (maskStep f ⟨0,cap,pre,true,true,z⟩) next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.pop p.remaining p.value p.present).eval d
  have hp : d1.regs p.present = false := by ctl_simp
  have hi : MaskRep p A ⟨0,cap,pre,true,true,z⟩ d1 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals try (solve | ctl_simp)
    apply stable z d _ ?_ hA
    constructor
    · intro i hv hp hd hr
      ctl_simp
    · intro i hn hc hp
      ctl_simp
  obtain ⟨u,m,hu,he,hm⟩ := contract d1 hi
  let next := (StructuredProgram.Atom.set p.down false).eval m
  have hseq : Eval (seqs [leaf, atom (.set p.down false)]) (u+1) d1 next :=
    .seq he (.seq (atom_eval _ _) (skip_eval _))
  have hrun : Eval (maskBody p leaf) (1+(u+1+1)+1) d next := by
    unfold maskBody maskDown
    exact .ite_true (n := 1+((u+1)+1+0)) hD (.seq (n := 1) (m := (u+1)+1+0) (atom_eval _ _) (.seq (n := (u+1)+1) (m := 0) (.ite_false (n := u+1) hp hseq) (skip_eval _)))
  refine ⟨_,next,by omega,hrun,?_⟩
  rcases hm with ⟨hR',hD',hN',hC',hP',hA'⟩
  unfold MaskRep maskStep
  simp only [ite_true,MaskCursor.down,MaskCursor.remaining,MaskCursor.running,MaskCursor.cap,MaskCursor.path,MaskCursor.acc]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | ctl_simp)
  apply stable (f pre.reverse z) m _ ?_ hA'
  constructor
  · intro i hv hp hd hr
    ctl_simp
  · intro i hn hc hp
    ctl_simp

/-- Original unrestricted leaf theorem, recovered as a special case. -/
theorem mask_leaf_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (B N C : Nat) (contract : MaskLeafContract p leaf f A B N C)
    (cap : Nat) (pre : List Bool) (z : β) (d : State r s)
    (h : MaskRep p A ⟨0,cap,pre,true,true,z⟩ d)
    (had : MaskAdmitted N C (⟨0,cap,pre,true,true,z⟩ : MaskCursor β)) :
    ∃ t next, t ≤ B+10 ∧ Eval (maskBody p leaf) t d next ∧
      MaskRep p A (maskStep f ⟨0,cap,pre,true,true,z⟩) next := by
  exact mask_leaf_at_eval p v leaf f A stable B cap pre z
    (fun a ha => contract cap pre z a (by simpa [MaskAdmitted] using had.1) had.2 ha) d h

theorem mask_body_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (B N C : Nat) (contract : MaskLeafContract p leaf f A B N C) :
    ∀ c d, c.running = true → MaskRep p A c d → MaskAdmitted N C c →
      ∃ t next, t ≤ B+10 ∧ Eval (maskBody p leaf) t d next ∧ MaskRep p A (maskStep f c) next := by
  intro c d hc hr had
  rcases c with ⟨n,cap,pre,down,running,z⟩
  change running = true at hc
  subst running
  cases down with
  | true =>
    cases n with
    | zero => exact mask_leaf_eval p v leaf f A stable B N C contract cap pre z d hr had
    | succ n =>
      obtain ⟨t,next,ht,he,hh⟩ := mask_enter_eval p v leaf f A stable n cap pre z d hr
      exact ⟨t,next,by omega,he,hh⟩
  | false =>
    cases pre with
    | nil =>
      obtain ⟨t,next,ht,he,hh⟩ := mask_stop_eval p v leaf f A stable n cap z d hr
      exact ⟨t,next,by omega,he,hh⟩
    | cons b pre =>
      cases b with
      | true =>
        obtain ⟨t,next,ht,he,hh⟩ := mask_return_true_eval p v leaf f A stable n cap pre z d hr
        exact ⟨t,next,by omega,he,hh⟩
      | false =>
        cases cap with
        | zero =>
          obtain ⟨t,next,ht,he,hh⟩ := mask_return_false_eval p v leaf f A stable n pre z d hr
          exact ⟨t,next,by omega,he,hh⟩
        | succ cap =>
          obtain ⟨t,next,ht,he,hh⟩ := mask_sibling_eval p v leaf f A stable n cap pre z d hr
          exact ⟨t,next,by omega,he,hh⟩

/-- Initialize just the two control registers; preserve the three data ports
and the accumulator frame. -/
theorem mask_init_eval {r s : Nat} (p : Ports r s) (v : Valid p)
    (A : β → State r s → Prop) (stable : Stable p A)
    (n cap : Nat) (down running : Bool) (z : β) (d : State r s)
    (h : MaskRep p A ⟨n,cap,[],down,running,z⟩ d) :
    ∃ next, Eval (init p) 2 d next ∧ MaskRep p A ⟨n,cap,[],true,true,z⟩ next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.set p.down true).eval d
  let d2 := (StructuredProgram.Atom.set p.running true).eval d1
  have he : Eval (init p) 2 d d2 := by
    unfold init
    exact .seq (atom_eval _ _) (.seq (atom_eval _ _) (skip_eval _))
  refine ⟨d2,he,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | ctl_simp)
  apply stable z d _ ?_ hA
  constructor
  · intro i hv hp hd hr
    ctl_simp
  · intro i hn hc hp
    ctl_simp

/-- End-to-end execution of the fixed mask command, including initialization
and final false guard. The sole service premise is the real leaf command
on admissible masks of the given width and original weight allowance. -/
theorem masks_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (B n cap : Nat) (contract : MaskLeafContract p leaf f A B n cap)
    (down running : Bool) (z : β) (d : State r s)
    (initial : MaskRep p A ⟨n,cap,[],down,running,z⟩ d) :
    ∃ t next, t ≤ (2*maskNodeCount n cap)*(B+11)+3 ∧ Eval (masks p leaf) t d next ∧
      MaskRep p A ⟨n,cap,[],false,false,foldMasks f n cap [] z⟩ next := by
  obtain ⟨m,hi,hm⟩ := mask_init_eval p v A stable n cap down running z d initial
  let R := fun c d => MaskRep p A c d ∧ MaskAdmitted n cap c
  have had : R ⟨n,cap,[],true,true,z⟩ m := ⟨hm,by simp [MaskAdmitted,weight]⟩
  have adv : ∀ c d, c.running = true → R c d →
      ∃ t next, t ≤ B+10 ∧ Eval (maskBody p leaf) t d next ∧ R (maskStep f c) next := by
    intro c d hc hr
    obtain ⟨t,next,ht,he,hh⟩ := mask_body_eval p v leaf f A stable B n cap contract c d hc hr.1 hr.2
    exact ⟨t,next,ht,he,hh,maskStep_admitted f n cap c hr.2⟩
  obtain ⟨u,next,hu,he,hr⟩ := measuredWalk (maskStep f) MaskCursor.running p.running
    (maskBody p leaf) (B+10) R (fun _ _ h => h.1.1) adv _ _ _ m
    (mask_root f n cap z).inductFrom rfl had
  refine ⟨2+u,next,?_,.seq hi he,hr.1⟩
  change u ≤ (2*maskNodeCount n cap)*(B+11)+1 at hu
  omega

#print axioms mask_body_eval
#print axioms mask_init_eval
#print axioms masks_eval
end GIR.Complexity.ProducerControl
