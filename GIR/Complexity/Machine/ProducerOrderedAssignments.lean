import GIR.Complexity.Machine.ProducerMaskExecution

/-! Ordered assignment execution. The old universal leaf contract
quantifies over arbitrary accumulator/path combinations. Actual signed
cluster admission needs the *preceding* assignments of the original
word order. Retain the measured mask controller, but prove the next
leaf contract from the suffix of its actual ordered walk. The visited
prefix is proof-side only, never stored in the finite machine. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls GIR.RobustRetrieval GIR.Counting

private theorem atom_eval {r s : Nat} (a : StructuredProgram.Atom r s) (d : State r s) :
    Eval (atom a) 1 d (a.eval d) := .base (.atom _ _)
private theorem skip_eval {r s : Nat} (d : State r s) :
    Eval (.base .skip) 0 d d := .base (.skip _)

local macro "ctl_simp" : tactic => `(tactic|
  simp (config := { zetaDelta := true }) [maskStep, MaskRep, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.ofCfg, BitProgram.execInstr, BitProgram.readRegs,
    List.replicate_succ, Function.update_same, Function.update_noteq, Ne.symm, *] )


set_option maxHeartbeats 1000000 in
theorem mask_leaf_at_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (B : Nat) (cap : Nat) (pre : List Bool) (z : β) (d : State r s)
    (contract : ∀ a, MaskRep p A ⟨0,cap,pre,true,true,z⟩ a →
      ∃ t next, t ≤ B ∧ Eval leaf t a next ∧
        MaskRep p A ⟨0,cap,pre,true,true,f pre.reverse z⟩ next)
    (h : MaskRep p A ⟨0,cap,pre,true,true,z⟩ d) :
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


abbrev Visited := List (List Bool)

def recordVisit (w : List Bool) (pre : Visited) : Visited := pre ++ [w]

theorem foldl_recordVisit (ws pre : Visited) :
    ws.foldl (fun a w => recordVisit w a) pre = pre ++ ws := by
  induction ws generalizing pre with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons,ih,recordVisit,List.append_assoc,List.singleton_append]

theorem assignment_visits (n : Nat) :
    foldMasks recordVisit n n [] [] = words n := by
  rw [assignments_fold,foldl_recordVisit]
  rfl

theorem maskStep_prefix (c : MaskCursor Visited) :
    ∃ tail, (maskStep recordVisit c).acc = c.acc ++ tail := by
  rcases c with ⟨n,cap,pre,down,running,z⟩
  cases down with
  | true =>
    cases n with
    | zero => exact ⟨[pre.reverse],rfl⟩
    | succ n => exact ⟨[],by simp [maskStep]⟩
  | false =>
    cases pre with
    | nil => exact ⟨[],by simp [maskStep]⟩
    | cons b pre =>
      cases b with
      | true => exact ⟨[],by simp [maskStep]⟩
      | false => cases cap <;> exact ⟨[],by simp [maskStep]⟩

theorem maskWalk_prefix {n : Nat} {a b : MaskCursor Visited}
    (h : MaskWalk recordVisit n a b) : ∃ tail, b.acc = a.acc ++ tail := by
  induction h with
  | nil => exact ⟨[],by simp⟩
  | @cons k c d hg hw ih =>
    obtain ⟨s,hs⟩ := maskStep_prefix c
    obtain ⟨t,ht⟩ := ih
    exact ⟨s++t,by rw [ht,hs,List.append_assoc]⟩

/-- The only arithmetic service premise is an actual leaf trace at
the exact next word in the source order. The remainder is a witness
from the concrete controller walk, not an arbitrary admitted mask. -/
def OrderedAssignmentContract {r s : Nat} (p : Ports r s) (leaf : Cmd r s)
    (A : Visited → State r s → Prop) (B : Nat) (all : Visited) : Prop :=
  ∀ cap rev pre rest d, all = pre ++ rev.reverse :: rest →
    MaskRep p A ⟨0,cap,rev,true,true,pre⟩ d →
    ∃ t next, t ≤ B ∧ Eval leaf t d next ∧
      MaskRep p A ⟨0,cap,rev,true,true,recordVisit rev.reverse pre⟩ next

theorem ordered_mask_body_eval {r s : Nat} (p : Ports r s) (v : Valid p)
    (leaf : Cmd r s) (A : Visited → State r s → Prop) (stable : Stable p A)
    (B : Nat) (all : Visited) (contract : OrderedAssignmentContract p leaf A B all)
    (c : MaskCursor Visited) (d : State r s) (hc : c.running = true)
    (hr : MaskRep p A c d)
    (suffix : ∃ tail, all = (maskStep recordVisit c).acc ++ tail) :
    ∃ t next, t ≤ B+10 ∧ Eval (maskBody p leaf) t d next ∧
      MaskRep p A (maskStep recordVisit c) next := by
  rcases c with ⟨n,cap,pre,down,running,z⟩
  change running = true at hc
  subst running
  cases down with
  | true =>
    cases n with
    | zero =>
      obtain ⟨tail,ht⟩ := suffix
      change all = (z++[pre.reverse])++tail at ht
      have hs : all = z++pre.reverse::tail := by
        simpa only [List.append_assoc,List.singleton_append] using ht
      exact mask_leaf_at_eval p v leaf recordVisit A stable B cap pre z d
        (fun a ha => contract cap pre z tail a hs ha) hr
    | succ n =>
      obtain ⟨t,next,ht,he,hh⟩ :=
        mask_enter_eval p v leaf recordVisit A stable n cap pre z d hr
      exact ⟨t,next,by omega,he,hh⟩
  | false =>
    cases pre with
    | nil =>
      obtain ⟨t,next,ht,he,hh⟩ := mask_stop_eval p v leaf recordVisit A stable n cap z d hr
      exact ⟨t,next,by omega,he,hh⟩
    | cons b pre =>
      cases b with
      | true =>
        obtain ⟨t,next,ht,he,hh⟩ := mask_return_true_eval p v leaf recordVisit A stable n cap pre z d hr
        exact ⟨t,next,by omega,he,hh⟩
      | false =>
        cases cap with
        | zero =>
          obtain ⟨t,next,ht,he,hh⟩ := mask_return_false_eval p v leaf recordVisit A stable n pre z d hr
          exact ⟨t,next,by omega,he,hh⟩
        | succ cap =>
          obtain ⟨t,next,ht,he,hh⟩ := mask_sibling_eval p v leaf recordVisit A stable n cap pre z d hr
          exact ⟨t,next,by omega,he,hh⟩

/-- Replay the actual suffix walk. Its final accumulated list supplies
the exact next-word split required at every arithmetic callback. -/
theorem ordered_mask_walk_eval {r s : Nat} (p : Ports r s) (v : Valid p)
    (leaf : Cmd r s) (A : Visited → State r s → Prop) (stable : Stable p A)
    (B : Nat) (all : Visited) (contract : OrderedAssignmentContract p leaf A B all)
    {n : Nat} {a b : MaskCursor Visited} (walk : MaskWalk recordVisit n a b)
    (hstop : b.running = false) (hall : b.acc = all)
    (d : State r s) (initial : MaskRep p A a d) :
    ∃ t out, t ≤ n*(B+11)+1 ∧
      Eval (.while p.running (maskBody p leaf)) t d out ∧ MaskRep p A b out := by
  induction walk generalizing d with
  | nil c =>
    exact ⟨1,d,by simp,Eval.while_false (initial.1.trans hstop),initial⟩
  | @cons k c e hg tail ih =>
    have hprefix : ∃ rest, all = (maskStep recordVisit c).acc ++ rest := by
      rw [← hall]
      exact maskWalk_prefix tail
    obtain ⟨u,m,hu,he,hm⟩ := ordered_mask_body_eval p v leaf A stable B all contract c d hg initial hprefix
    obtain ⟨w,out,hw,hr,hend⟩ := ih m hm
    refine ⟨u+w+1,out,?_,Eval.while_true (initial.1.trans hg) he hr,hend⟩
    rw [Nat.succ_mul]
    omega

/-- Concrete full local assignment traversal with exact source order,
restored controller width and cap, and measured execution. -/
theorem ordered_assignments_eval {r s : Nat} (p : Ports r s) (v : Valid p)
    (leaf : Cmd r s) (A : Visited → State r s → Prop) (stable : Stable p A)
    (B n : Nat) (contract : OrderedAssignmentContract p leaf A B (words n))
    (down running : Bool) (d : State r s)
    (initial : MaskRep p A ⟨n,n,[],down,running,[]⟩ d) :
    ∃ t out, t ≤ (2*maskNodeCount n n)*(B+11)+3 ∧
      Eval (assignments p leaf) t d out ∧
      MaskRep p A ⟨n,n,[],false,false,words n⟩ out := by
  obtain ⟨m,hi,hm⟩ := mask_init_eval p v A stable n n down running [] d initial
  have walk := mask_root recordVisit n n []
  rw [assignment_visits] at walk
  obtain ⟨u,out,hu,he,hout⟩ :=
    ordered_mask_walk_eval p v leaf A stable B (words n) contract walk rfl rfl m hm
  exact ⟨2+u,out,by omega,hi.seq he,hout⟩

#print axioms mask_leaf_at_eval
#print axioms assignment_visits
#print axioms maskWalk_prefix
#print axioms ordered_mask_body_eval
#print axioms ordered_mask_walk_eval
#print axioms ordered_assignments_eval
end GIR.Complexity.ProducerControl
