import GIR.Complexity.Machine.ProducerMaskExecution

/-! The controller is unchanged. The physical execution theorem follows
its actual finite walk, permitting a callback contract only at the
next ordered assignment. This is necessary for finite coefficient
reserves: arbitrary repeats of an admitted assignment are not allowed. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls
open GIR.Counting GIR.RobustRetrieval

def appendAssignment (bits : Mask) (seen : List Mask) : List Mask := seen++[bits]

theorem fold_append_assignment (xs seen : List Mask) :
    xs.foldl (fun a b => appendAssignment b a) seen = seen++xs := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,appendAssignment,List.append_assoc,List.singleton_append]

theorem step_history (c : MaskCursor (List Mask)) :
    ∃ suffix, (maskStep appendAssignment c).acc = c.acc++suffix := by
  rcases c with ⟨n,cap,path,down,running,seen⟩
  cases down with
  | true =>
    cases n with
    | zero => exact ⟨[path.reverse],rfl⟩
    | succ n => exact ⟨[],by simp [maskStep]⟩
  | false =>
    cases path with
    | nil => exact ⟨[],by simp [maskStep]⟩
    | cons b path =>
      cases b with
      | true => exact ⟨[],by simp [maskStep]⟩
      | false => cases cap <;> exact ⟨[],by simp [maskStep]⟩

theorem walk_history {k a b} (w : MaskWalk appendAssignment k a b) :
    ∃ suffix, b.acc = a.acc++suffix := by
  induction w with
  | nil => exact ⟨[],by simp⟩
  | @cons n c b hg tail ih =>
    obtain ⟨pre,hpre⟩ := step_history c
    obtain ⟨rest,hrest⟩ := ih
    exact ⟨pre++rest,by rw [hrest,hpre,List.append_assoc]⟩

def OrderedLeafContract {r s : Nat} (p : Ports r s) (leaf : Cmd r s)
    (A : List Mask → State r s → Prop) (B : Nat) (ws : List Mask) : Prop :=
  ∀ seen path rest cap d, ws = seen++path.reverse::rest →
    MaskRep p A ⟨0,cap,path,true,true,seen⟩ d →
    ∃ t next, t ≤ B ∧ Eval leaf t d next ∧
      MaskRep p A ⟨0,cap,path,true,true,appendAssignment path.reverse seen⟩ next

theorem ordered_body_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (A : List Mask → State r s → Prop) (stable : Stable p A)
    (B : Nat) (ws : List Mask) (contract : OrderedLeafContract p leaf A B ws)
    (c b : MaskCursor (List Mask)) (k : Nat)
    (tail : MaskWalk appendAssignment k (maskStep appendAssignment c) b)
    (hend : b.acc = ws) (d : State r s) (hg : c.running = true) (hd : MaskRep p A c d) :
    ∃ t next, t ≤ B+10 ∧ Eval (maskBody p leaf) t d next ∧
      MaskRep p A (maskStep appendAssignment c) next := by
  rcases c with ⟨n,cap,path,down,running,seen⟩
  change running = true at hg
  subst running
  cases down with
  | true =>
    cases n with
    | zero =>
      obtain ⟨rest,hrest⟩ := walk_history tail
      have hsplit : ws = seen++path.reverse::rest := by
        rw [← hend,hrest]
        simp [maskStep,appendAssignment,List.append_assoc]
      exact mask_leaf_at_eval p v leaf appendAssignment A stable B cap path seen
        (fun e h => contract seen path rest cap e hsplit h) d hd
    | succ n =>
      obtain ⟨t,next,ht,he,hh⟩ := mask_enter_eval p v leaf appendAssignment A stable n cap path seen d hd
      exact ⟨t,next,by omega,he,hh⟩
  | false =>
    cases path with
    | nil =>
      obtain ⟨t,next,ht,he,hh⟩ := mask_stop_eval p v leaf appendAssignment A stable n cap seen d hd
      exact ⟨t,next,by omega,he,hh⟩
    | cons bit path =>
      cases bit with
      | true =>
        obtain ⟨t,next,ht,he,hh⟩ := mask_return_true_eval p v leaf appendAssignment A stable n cap path seen d hd
        exact ⟨t,next,by omega,he,hh⟩
      | false =>
        cases cap with
        | zero =>
          obtain ⟨t,next,ht,he,hh⟩ := mask_return_false_eval p v leaf appendAssignment A stable n path seen d hd
          exact ⟨t,next,by omega,he,hh⟩
        | succ cap =>
          obtain ⟨t,next,ht,he,hh⟩ := mask_sibling_eval p v leaf appendAssignment A stable n cap path seen d hd
          exact ⟨t,next,by omega,he,hh⟩

theorem ordered_walk_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (A : List Mask → State r s → Prop) (stable : Stable p A)
    (B : Nat) (ws : List Mask) (contract : OrderedLeafContract p leaf A B ws)
    {k a b} (walk : MaskWalk appendAssignment k a b)
    (hend : b.acc = ws) (hstop : b.running = false)
    (d : State r s) (hd : MaskRep p A a d) :
    ∃ t next, t ≤ k*(B+11)+1 ∧ Eval (.while p.running (maskBody p leaf)) t d next ∧
      MaskRep p A b next := by
  induction walk generalizing d with
  | nil c =>
    exact ⟨1,d,by simp,.while_false (hd.1.trans hstop),hd⟩
  | @cons n c b hg tail ih =>
    obtain ⟨u,m,hu,he,hm⟩ := ordered_body_eval p v leaf A stable B ws contract c b n tail hend d hg hd
    obtain ⟨t,next,ht,hr,hn⟩ := ih m hm
    refine ⟨u+t+1,next,?_,.while_true (hd.1.trans hg) he hr,hn⟩
    rw [Nat.succ_mul]
    omega

/-- Every assignment is visited in the original false-first order.
The callback sees an actual ordered split of words, not arbitrary
membership; the budget counts each controller guard. -/
theorem ordered_assignments_eval {r s : Nat} (p : Ports r s) (v : Valid p)
    (leaf : Cmd r s) (A : List Mask → State r s → Prop) (stable : Stable p A)
    (B n : Nat) (contract : OrderedLeafContract p leaf A B (words n))
    (d : State r s) (down running : Bool)
    (hd : MaskRep p A ⟨n,n,[],down,running,[]⟩ d) :
    ∃ t next, t ≤ (2*maskNodeCount n n)*(B+11)+3 ∧
      Eval (assignments p leaf) t d next ∧
      MaskRep p A ⟨n,n,[],false,false,words n⟩ next := by
  obtain ⟨m,hi,hm⟩ := mask_init_eval p v A stable n n down running [] d hd
  have he : foldMasks appendAssignment n n [] [] = words n := by
    rw [assignments_fold,fold_append_assignment,List.nil_append]
  have hw := mask_root appendAssignment n n []
  rw [he] at hw
  obtain ⟨u,next,hu,hr,hfinal⟩ :=
    ordered_walk_eval p v leaf A stable B (words n) contract hw rfl rfl m hm
  refine ⟨2+u,next,?_,hi.seq hr,hfinal⟩
  omega

#print axioms fold_append_assignment
#print axioms walk_history
#print axioms ordered_walk_eval
#print axioms ordered_assignments_eval
end GIR.Complexity.ProducerControl
