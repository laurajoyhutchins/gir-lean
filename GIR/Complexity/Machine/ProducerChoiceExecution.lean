import GIR.Complexity.Machine.ProducerMaskExecution

/-! Physical mixed-radix traversal and measured unary frame transfers. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls GIR.Counting

private theorem atom_eval {r s : Nat} (a : StructuredProgram.Atom r s) (d : State r s) :
    Eval (atom a) 1 d (a.eval d) := .base (.atom _ _)
private theorem skip_eval {r s : Nat} (d : State r s) :
    Eval (.base .skip) 0 d d := .base (.skip _)

def drain {r s : Nat} (p : Ports r s) (src dst : Fin s) : Cmd r s :=
  .while p.value (seqs [atom (.push dst p.value), atom (.pop src p.value p.present)])

def DrainOutside {r s : Nat} (p : Ports r s) (src dst : Fin s) (a b : State r s) : Prop :=
  (∀ i, i ≠ p.value → i ≠ p.present → b.regs i = a.regs i) ∧
  (∀ i, i ≠ src → i ≠ dst → b.stacks i = a.stacks i)

private theorem drainOutside_trans {r s : Nat} {p : Ports r s} {src dst : Fin s}
    {a b c : State r s} (h : DrainOutside p src dst a b) (h' : DrainOutside p src dst b c) :
    DrainOutside p src dst a c :=
  ⟨fun i h1 h2 => (h'.1 i h1 h2).trans (h.1 i h1 h2),
   fun i h1 h2 => (h'.2 i h1 h2).trans (h.2 i h1 h2)⟩

/- The current bit has already been popped. Consume exactly m true marks
and the false delimiter, pushing the marks onto the destination. -/
set_option maxHeartbeats 1000000 in
theorem drain_eval {r s : Nat} (p : Ports r s) (hvp : p.value ≠ p.present)
    (src dst : Fin s) (hsd : src ≠ dst) (m : Nat) (suffix acc : List Bool)
    (d : State r s) (hv : d.regs p.value = decide (0 < m)) (hp : d.regs p.present = true)
    (hs : d.stacks src = (radixWord m).tail ++ suffix) (hd : d.stacks dst = acc) :
    ∃ next, Eval (drain p src dst) (3*m+1) d next ∧ next.regs p.value = false ∧
      next.regs p.present = true ∧ next.stacks src = suffix ∧
      next.stacks dst = List.replicate m true ++ acc ∧ DrainOutside p src dst d next := by
  induction m generalizing d acc with
  | zero =>
    have hf : d.regs p.value = false := by simpa using hv
    refine ⟨d,.while_false hf,hf,hp,?_,?_,⟨?_,?_⟩⟩
    · simpa [radixWord] using hs
    · simpa using hd
    · intros; rfl
    · intros; rfl
  | succ m ih =>
    have ht : d.regs p.value = true := by simpa using hv
    have hsrc : d.stacks src = radixWord m ++ suffix := by
      simpa [radixWord,List.replicate_succ] using hs
    let d1 := (StructuredProgram.Atom.push dst p.value).eval d
    let d2 := (StructuredProgram.Atom.pop src p.value p.present).eval d1
    have he : Eval (seqs [atom (.push dst p.value), atom (.pop src p.value p.present)]) 2 d d2 :=
      .seq (atom_eval _ _) (.seq (atom_eval _ _) (skip_eval _))
    have hv2 : d2.regs p.value = decide (0 < m) := by
      cases m <;> simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,radixWord,List.replicate_succ,Function.update_same,Function.update_noteq,Ne.symm, *]
    have hp2 : d2.regs p.present = true := by
      cases m <;> simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,radixWord,List.replicate_succ,Function.update_same,Function.update_noteq,Ne.symm, *]
    have hs2 : d2.stacks src = (radixWord m).tail ++ suffix := by
      cases m <;> simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,radixWord,List.replicate_succ,Function.update_same,Function.update_noteq,Ne.symm, *]
    have hd2 : d2.stacks dst = true::acc := by
      simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,Function.update_same,Function.update_noteq,Ne.symm, *]
    have hout : DrainOutside p src dst d d2 := by
      constructor <;> intro i ha hb <;> simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,Function.update_same,Function.update_noteq,Ne.symm, *]
    obtain ⟨next,hr,hv',hp',hs',hd',ho'⟩ := ih (true::acc) d2 hv2 hp2 hs2 hd2
    refine ⟨next,?_,hv',hp',hs',?_,drainOutside_trans hout ho'⟩
    · unfold drain at hr ⊢
      have hloop := Eval.while_true ht he hr
      have hc : 2+(3*m+1)+1 = 3*(m+1)+1 := by omega
      rw [hc] at hloop
      exact hloop
    · rw [hd',List.replicate_succ',List.append_assoc]; rfl

#print axioms drain_eval

/-- The two frame archives have equal lengths. Their reconstructed radices,
followed by the unread suffix, are exactly the original radix archive. -/
def ChoiceAdmitted (ds : List Nat) (c : ChoiceCursor β) : Prop :=
  c.budget.length = c.digits.length ∧
    (List.zipWith (fun b d => b+d+1) c.budget c.digits).reverse ++ c.remaining = ds

theorem choiceStep_admitted (f : List Nat → β → β) (ds : List Nat) (c : ChoiceCursor β)
    (h : ChoiceAdmitted ds c) : ChoiceAdmitted ds (choiceStep f c) := by
  rcases c with ⟨remaining,budget,digits,down,running,z⟩
  cases down with
  | true =>
    cases remaining with
    | nil => simpa [ChoiceAdmitted,choiceStep] using h
    | cons m rest =>
      cases m with
      | zero => simpa [ChoiceAdmitted,choiceStep] using h
      | succ m => simpa [ChoiceAdmitted,choiceStep,List.reverse_cons,List.append_assoc,Nat.add_comm] using h
  | false =>
    cases budget with
    | nil => simpa [ChoiceAdmitted,choiceStep] using h
    | cons m bs =>
      cases digits with
      | nil => simp [ChoiceAdmitted] at h
      | cons d pre =>
        cases m with
        | zero => simpa [ChoiceAdmitted,choiceStep,List.reverse_cons,List.append_assoc] using h
        | succ m => simpa [ChoiceAdmitted,choiceStep,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem choice_enter_bound (ds rest bs pre : List Nat) (m : Nat) (z : β)
    (h : ChoiceAdmitted ds ⟨(m+1)::rest,bs,pre,true,true,z⟩) : m ≤ ds.sum := by
  have he := congrArg List.sum h.2
  simp [List.sum_append,List.sum_reverse,List.sum_cons] at he
  omega

theorem choice_restore_bound (ds rest bs pre : List Nat) (d : Nat) (z : β)
    (h : ChoiceAdmitted ds ⟨rest,0::bs,d::pre,false,true,z⟩) : d ≤ ds.sum := by
  have he := congrArg List.sum h.2
  simp [List.sum_append,List.sum_reverse,List.sum_cons] at he
  omega

#print axioms choiceStep_admitted
#print axioms choice_enter_bound
#print axioms choice_restore_bound

local macro "choice_simp" : tactic => `(tactic|
  simp (config := { zetaDelta := true }) [choiceStep, ChoiceRep, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.ofCfg, BitProgram.execInstr, BitProgram.readRegs, radixWords, radixWord,
    List.replicate_succ, Function.update_same, Function.update_noteq, Ne.symm, *])

set_option maxHeartbeats 1000000 in
theorem choice_zero_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Nat → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (rest bs pre : List Nat) (z : β) (d : State r s)
    (h : ChoiceRep p A ⟨0::rest,bs,pre,true,true,z⟩ d) :
    ∃ t next, t ≤ 12 ∧ Eval (choiceBody p leaf) t d next ∧
      ChoiceRep p A (choiceStep f ⟨0::rest,bs,pre,true,true,z⟩) next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.peek p.remaining p.value p.present).eval d
  let d2 := (StructuredProgram.Atom.pop p.remaining p.value p.present).eval d1
  let d3 := (StructuredProgram.Atom.push p.remaining p.value).eval d2
  let d4 := (StructuredProgram.Atom.set p.down false).eval d3
  have h1 : d1.regs p.present = true := by choice_simp
  have h2 : d2.regs p.value = false := by choice_simp
  have he : Eval (choiceBody p leaf) 7 d d4 := by
    unfold choiceBody choiceDown
    exact .ite_true hD (.seq (atom_eval _ _) (.seq (.ite_true h1 (.seq (atom_eval _ _) (.seq (.ite_false h2 (.seq (atom_eval _ _) (.seq (atom_eval _ _) (skip_eval _)))) (skip_eval _)))) (skip_eval _)))
  refine ⟨7,d4,by decide,he,?_⟩
  unfold ChoiceRep choiceStep
  simp only [Bool.false_eq_true,ite_false,ite_true,ChoiceCursor.down,ChoiceCursor.remaining,ChoiceCursor.running,ChoiceCursor.budget,ChoiceCursor.digits,ChoiceCursor.acc]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | choice_simp)
  apply stable z d _ ?_ hA
  constructor
  · intro i hv hp hd hr
    choice_simp
  · intro i hn hc hp
    choice_simp

set_option maxHeartbeats 1000000 in
theorem choice_stop_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Nat → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (rest pre : List Nat) (z : β) (d : State r s)
    (h : ChoiceRep p A ⟨rest,[],pre,false,true,z⟩ d) :
    ∃ t next, t ≤ 12 ∧ Eval (choiceBody p leaf) t d next ∧
      ChoiceRep p A (choiceStep f ⟨rest,[],pre,false,true,z⟩) next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.pop p.budget p.value p.present).eval d
  let d2 := (StructuredProgram.Atom.set p.running false).eval d1
  have h1 : d1.regs p.present = false := by choice_simp
  have he : Eval (choiceBody p leaf) 4 d d2 := by
    unfold choiceBody choiceUp
    exact .ite_false hD (.seq (atom_eval _ _) (.seq (.ite_false h1 (atom_eval _ _)) (skip_eval _)))
  refine ⟨4,d2,by decide,he,?_⟩
  unfold ChoiceRep choiceStep
  simp only [Bool.false_eq_true,ite_false,ite_true,ChoiceCursor.down,ChoiceCursor.remaining,ChoiceCursor.running,ChoiceCursor.budget,ChoiceCursor.digits,ChoiceCursor.acc]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | choice_simp)
  apply stable z d _ ?_ hA
  constructor
  · intro i hv hp hd hr
    choice_simp
  · intro i hn hc hp
    choice_simp

set_option maxHeartbeats 1000000 in
theorem choice_sibling_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Nat → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (rest bs pre : List Nat) (m dgt : Nat) (z : β) (d : State r s)
    (h : ChoiceRep p A ⟨rest,(m+1)::bs,dgt::pre,false,true,z⟩ d) :
    ∃ t next, t ≤ 12 ∧ Eval (choiceBody p leaf) t d next ∧
      ChoiceRep p A (choiceStep f ⟨rest,(m+1)::bs,dgt::pre,false,true,z⟩) next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.pop p.budget p.value p.present).eval d
  let d2 := (StructuredProgram.Atom.push p.path p.value).eval d1
  let d3 := (StructuredProgram.Atom.set p.down true).eval d2
  have h1 : d1.regs p.present = true := by choice_simp
  have h2 : d1.regs p.value = true := by choice_simp
  have he : Eval (choiceBody p leaf) 6 d d3 := by
    unfold choiceBody choiceUp
    exact .ite_false hD (.seq (atom_eval _ _) (.seq (.ite_true h1 (.ite_true h2 (.seq (atom_eval _ _) (.seq (atom_eval _ _) (skip_eval _))))) (skip_eval _)))
  refine ⟨6,d3,by decide,he,?_⟩
  unfold ChoiceRep choiceStep
  simp only [Bool.false_eq_true,ite_false,ite_true,ChoiceCursor.down,ChoiceCursor.remaining,ChoiceCursor.running,ChoiceCursor.budget,ChoiceCursor.digits,ChoiceCursor.acc]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | choice_simp)
  apply stable z d _ ?_ hA
  constructor
  · intro i hv hp hd hr
    choice_simp
  · intro i hn hc hp
    choice_simp


set_option maxHeartbeats 1000000 in
theorem choice_enter_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Nat → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (rest bs pre : List Nat) (m : Nat) (z : β) (d : State r s)
    (h : ChoiceRep p A ⟨(m+1)::rest,bs,pre,true,true,z⟩ d) :
    ∃ t next, t ≤ 3*m+12 ∧ Eval (choiceBody p leaf) t d next ∧
      ChoiceRep p A (choiceStep f ⟨(m+1)::rest,bs,pre,true,true,z⟩) next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.peek p.remaining p.value p.present).eval d
  let d2 := (StructuredProgram.Atom.pop p.remaining p.value p.present).eval d1
  let d3 := (StructuredProgram.Atom.set p.value false).eval d2
  let d4 := (StructuredProgram.Atom.push p.budget p.value).eval d3
  let d5 := (StructuredProgram.Atom.push p.path p.value).eval d4
  let d6 := (StructuredProgram.Atom.pop p.remaining p.value p.present).eval d5
  have h1 : d1.regs p.present = true := by choice_simp
  have h2 : d2.regs p.value = true := by choice_simp
  have hv6 : d6.regs p.value = decide (0 < m) := by cases m <;> choice_simp
  have hp6 : d6.regs p.present = true := by cases m <;> choice_simp
  have hs6 : d6.stacks p.remaining = (radixWord m).tail ++ radixWords rest := by cases m <;> choice_simp
  have hd6 : d6.stacks p.budget = false::radixWords bs := by choice_simp
  obtain ⟨next,hr,hv',hp',hs',hd',hout⟩ := drain_eval p hvp p.remaining p.budget hrb m (radixWords rest) (false::radixWords bs) d6 hv6 hp6 hs6 hd6
  have henter := Eval.seq (atom_eval (.set p.value false) d2)
    (Eval.seq (atom_eval (.push p.budget p.value) d3)
    (Eval.seq (atom_eval (.push p.path p.value) d4)
    (Eval.seq (atom_eval (.pop p.remaining p.value p.present) d5)
    (Eval.seq hr (skip_eval next)))))
  have henter' : Eval (choiceEnter p) (4+(3*m+1)) d2 next := by
    have hc : 1+(1+(1+(1+((3*m+1)+0)))) = 4+(3*m+1) := by omega
    rw [hc] at henter
    exact henter
  have hvbranch : Eval (.ite p.value (choiceEnter p)
      (seqs [atom (.push p.remaining p.value), atom (.set p.down false)]))
      (4+(3*m+1)+1) d2 next := .ite_true (n := 4+(3*m+1)) h2 henter'
  have hpop := Eval.seq (atom_eval (.pop p.remaining p.value p.present) d1)
    (Eval.seq hvbranch (skip_eval next))
  have hpbranch : Eval (.ite p.present
      (seqs [atom (.pop p.remaining p.value p.present),
        .ite p.value (choiceEnter p) (seqs [atom (.push p.remaining p.value), atom (.set p.down false)])])
      (seqs [leaf, atom (.set p.down false)])) (1+(4+(3*m+1)+1+0)+1) d1 next :=
    .ite_true (n := 1+(4+(3*m+1)+1+0)) h1 hpop
  have hdown := Eval.seq (atom_eval (.peek p.remaining p.value p.present) d)
    (Eval.seq hpbranch (skip_eval next))
  have hrun' : Eval (choiceBody p leaf) (1+(1+(4+(3*m+1)+1+0)+1+0)+1) d next :=
    .ite_true (n := 1+(1+(4+(3*m+1)+1+0)+1+0)) hD hdown
  have hrun : Eval (choiceBody p leaf) (3*m+10) d next := by
    have hc : 1+(1+(4+(3*m+1)+1+0)+1+0)+1 = 3*m+10 := by omega
    rw [hc] at hrun'
    exact hrun'
  refine ⟨3*m+10,next,by omega,hrun,?_⟩
  have hA6 : A z d6 := by
    apply stable z d _ ?_ hA
    constructor
    · intro i hv hp hd hr
      choice_simp
    · intro i hn hc hp
      choice_simp
  have hA' : A z next := stable z d6 next ⟨fun i hv hp _ _ => hout.1 i hv hp,
    fun i hn hc _ => hout.2 i hn hc⟩ hA6
  refine ⟨?_,?_,?_,?_,?_,hA'⟩
  · rw [hout.1 p.running hvr.symm hpr.symm]; choice_simp
  · rw [hout.1 p.down hvd.symm hpd.symm]; choice_simp
  · exact hs'
  · simpa [choiceStep,radixWords,radixWord,List.append_assoc] using hd'
  · rw [hout.2 p.path hrp.symm hbp.symm]; choice_simp


set_option maxHeartbeats 1000000 in
theorem choice_restore_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Nat → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (rest bs pre : List Nat) (digit : Nat) (z : β) (d : State r s)
    (h : ChoiceRep p A ⟨rest,0::bs,digit::pre,false,true,z⟩ d) :
    ∃ t next, t ≤ 3*digit+12 ∧ Eval (choiceBody p leaf) t d next ∧
      ChoiceRep p A (choiceStep f ⟨rest,0::bs,digit::pre,false,true,z⟩) next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.pop p.budget p.value p.present).eval d
  let d2 := (StructuredProgram.Atom.set p.value false).eval d1
  let d3 := (StructuredProgram.Atom.push p.remaining p.value).eval d2
  let d4 := (StructuredProgram.Atom.set p.value true).eval d3
  let d5 := (StructuredProgram.Atom.push p.remaining p.value).eval d4
  let d6 := (StructuredProgram.Atom.pop p.path p.value p.present).eval d5
  have h1 : d1.regs p.present = true := by choice_simp
  have h2 : d1.regs p.value = false := by choice_simp
  have hv6 : d6.regs p.value = decide (0 < digit) := by cases digit <;> choice_simp
  have hp6 : d6.regs p.present = true := by cases digit <;> choice_simp
  have hs6 : d6.stacks p.path = (radixWord digit).tail ++ radixWords pre := by cases digit <;> choice_simp
  have hd6 : d6.stacks p.remaining = true::false::radixWords rest := by choice_simp
  obtain ⟨next,hr,hv',hp',hs',hd',hout⟩ := drain_eval p hvp p.path p.remaining hrp.symm digit (radixWords pre) (true::false::radixWords rest) d6 hv6 hp6 hs6 hd6
  have hrestore := Eval.seq (atom_eval (.set p.value false) d1)
    (Eval.seq (atom_eval (.push p.remaining p.value) d2)
    (Eval.seq (atom_eval (.set p.value true) d3)
    (Eval.seq (atom_eval (.push p.remaining p.value) d4)
    (Eval.seq (atom_eval (.pop p.path p.value p.present) d5)
    (Eval.seq hr (skip_eval next))))))
  have hrestore' : Eval (choiceRestore p) (5+(3*digit+1)) d1 next := by
    have hc : 1+(1+(1+(1+(1+((3*digit+1)+0))))) = 5+(3*digit+1) := by omega
    rw [hc] at hrestore
    exact hrestore
  have hvbranch : Eval (.ite p.value
      (seqs [atom (.push p.path p.value), atom (.set p.down true)]) (choiceRestore p))
      (5+(3*digit+1)+1) d1 next := .ite_false (n := 5+(3*digit+1)) h2 hrestore'
  have hpbranch : Eval (.ite p.present
      (.ite p.value (seqs [atom (.push p.path p.value), atom (.set p.down true)]) (choiceRestore p))
      (atom (.set p.running false))) (5+(3*digit+1)+1+1) d1 next :=
    .ite_true (n := 5+(3*digit+1)+1) h1 hvbranch
  have hup := Eval.seq (atom_eval (.pop p.budget p.value p.present) d) (Eval.seq hpbranch (skip_eval next))
  have hrun' : Eval (choiceBody p leaf) (1+(5+(3*digit+1)+1+1+0)+1) d next :=
    .ite_false (n := 1+(5+(3*digit+1)+1+1+0)) hD hup
  have hrun : Eval (choiceBody p leaf) (3*digit+10) d next := by
    have hc : 1+(5+(3*digit+1)+1+1+0)+1 = 3*digit+10 := by omega
    rw [hc] at hrun'
    exact hrun'
  refine ⟨3*digit+10,next,by omega,hrun,?_⟩
  have hA6 : A z d6 := by
    apply stable z d _ ?_ hA
    constructor
    · intro i hv hp hd hr
      choice_simp
    · intro i hn hc hp
      choice_simp
  have hA' : A z next := stable z d6 next ⟨fun i hv hp _ _ => hout.1 i hv hp,
    fun i hn _ hp => hout.2 i hp hn⟩ hA6
  refine ⟨?_,?_,?_,?_,?_,hA'⟩
  · rw [hout.1 p.running hvr.symm hpr.symm]; choice_simp
  · rw [hout.1 p.down hvd.symm hpd.symm]; choice_simp
  · simpa [choiceStep,radixWords,radixWord,List.replicate_succ',List.append_assoc] using hd'
  · rw [hout.2 p.budget hbp hrb.symm]; choice_simp
  · exact hs'

/-- Only actual admitted leaves must satisfy the service contract. -/
def ChoiceLeafContract {r s : Nat} (p : Ports r s) (leaf : Cmd r s)
    (f : List Nat → β → β) (A : β → State r s → Prop) (B : Nat) (ds : List Nat) : Prop :=
  ∀ bs pre z d, ChoiceAdmitted ds ⟨[],bs,pre,true,true,z⟩ →
    ChoiceRep p A ⟨[],bs,pre,true,true,z⟩ d →
    ∃ t next, t ≤ B ∧ Eval leaf t d next ∧ ChoiceRep p A ⟨[],bs,pre,true,true,f pre.reverse z⟩ next

set_option maxHeartbeats 1000000 in
theorem choice_leaf_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Nat → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (B : Nat) (ds : List Nat) (contract : ChoiceLeafContract p leaf f A B ds)
    (bs pre : List Nat) (z : β) (d : State r s)
    (h : ChoiceRep p A ⟨[],bs,pre,true,true,z⟩ d)
    (had : ChoiceAdmitted ds (⟨[],bs,pre,true,true,z⟩ : ChoiceCursor β)) :
    ∃ t next, t ≤ B+12 ∧ Eval (choiceBody p leaf) t d next ∧
      ChoiceRep p A (choiceStep f ⟨[],bs,pre,true,true,z⟩) next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.peek p.remaining p.value p.present).eval d
  have hp : d1.regs p.present = false := by choice_simp
  have hi : ChoiceRep p A ⟨[],bs,pre,true,true,z⟩ d1 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals try (solve | choice_simp)
    apply stable z d _ ?_ hA
    constructor
    · intro i hv hp hd hr
      choice_simp
    · intro i hn hc hp
      choice_simp
  obtain ⟨u,m,hu,he,hm⟩ := contract bs pre z d1 had hi
  let next := (StructuredProgram.Atom.set p.down false).eval m
  have hseq : Eval (seqs [leaf, atom (.set p.down false)]) (u+1) d1 next :=
    .seq he (.seq (atom_eval _ _) (skip_eval _))
  have hrun : Eval (choiceBody p leaf) (1+(u+1+1)+1) d next := by
    unfold choiceBody choiceDown
    exact .ite_true (n := 1+((u+1)+1+0)) hD (.seq (n := 1) (m := (u+1)+1+0) (atom_eval _ _) (.seq (n := (u+1)+1) (m := 0) (.ite_false (n := u+1) hp hseq) (skip_eval _)))
  refine ⟨_,next,by omega,hrun,?_⟩
  rcases hm with ⟨hR',hD',hN',hC',hP',hA'⟩
  unfold ChoiceRep choiceStep
  simp only [ite_true,ChoiceCursor.down,ChoiceCursor.remaining,ChoiceCursor.running,ChoiceCursor.budget,ChoiceCursor.digits,ChoiceCursor.acc]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | choice_simp)
  apply stable (f pre.reverse z) m _ ?_ hA'
  constructor
  · intro i hv hp hd hr
    choice_simp
  · intro i hn hc hp
    choice_simp


theorem choice_body_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Nat → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (B : Nat) (ds : List Nat) (contract : ChoiceLeafContract p leaf f A B ds) :
    ∀ c d, c.running = true → ChoiceRep p A c d → ChoiceAdmitted ds c →
      ∃ t next, t ≤ B+3*ds.sum+12 ∧ Eval (choiceBody p leaf) t d next ∧ ChoiceRep p A (choiceStep f c) next := by
  intro c d hc hr had
  rcases c with ⟨rest,bs,pre,down,running,z⟩
  change running = true at hc
  subst running
  cases down with
  | true =>
    cases rest with
    | nil =>
      obtain ⟨t,next,ht,he,hh⟩ := choice_leaf_eval p v leaf f A stable B ds contract bs pre z d hr had
      exact ⟨t,next,by omega,he,hh⟩
    | cons m rest =>
      cases m with
      | zero =>
        obtain ⟨t,next,ht,he,hh⟩ := choice_zero_eval p v leaf f A stable rest bs pre z d hr
        exact ⟨t,next,by omega,he,hh⟩
      | succ m =>
        have hm := choice_enter_bound ds rest bs pre m z had
        obtain ⟨t,next,ht,he,hh⟩ := choice_enter_eval p v leaf f A stable rest bs pre m z d hr
        exact ⟨t,next,by omega,he,hh⟩
  | false =>
    cases bs with
    | nil =>
      obtain ⟨t,next,ht,he,hh⟩ := choice_stop_eval p v leaf f A stable rest pre z d hr
      exact ⟨t,next,by omega,he,hh⟩
    | cons m bs =>
      cases pre with
      | nil => simp [ChoiceAdmitted] at had
      | cons digit pre =>
        cases m with
        | zero =>
          have hm := choice_restore_bound ds rest bs pre digit z had
          obtain ⟨t,next,ht,he,hh⟩ := choice_restore_eval p v leaf f A stable rest bs pre digit z d hr
          exact ⟨t,next,by omega,he,hh⟩
        | succ m =>
          obtain ⟨t,next,ht,he,hh⟩ := choice_sibling_eval p v leaf f A stable rest bs pre m digit z d hr
          exact ⟨t,next,by omega,he,hh⟩

theorem choice_init_eval {r s : Nat} (p : Ports r s) (v : Valid p)
    (A : β → State r s → Prop) (stable : Stable p A)
    (ds : List Nat) (down running : Bool) (z : β) (d : State r s)
    (h : ChoiceRep p A ⟨ds,[],[],down,running,z⟩ d) :
    ∃ next, Eval (init p) 2 d next ∧ ChoiceRep p A ⟨ds,[],[],true,true,z⟩ next := by
  rcases v with ⟨hvp,hvd,hvr,hpd,hpr,hdr,hrb,hrp,hbp⟩
  rcases h with ⟨hR,hD,hN,hC,hP,hA⟩
  let d1 := (StructuredProgram.Atom.set p.down true).eval d
  let d2 := (StructuredProgram.Atom.set p.running true).eval d1
  have he : Eval (init p) 2 d d2 := by
    unfold init
    exact .seq (atom_eval _ _) (.seq (atom_eval _ _) (skip_eval _))
  refine ⟨d2,he,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | choice_simp)
  apply stable z d _ ?_ hA
  constructor
  · intro i hv hp hd hr
    choice_simp
  · intro i hn hc hp
    choice_simp

theorem choices_eval {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Nat → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (B : Nat) (ds : List Nat) (contract : ChoiceLeafContract p leaf f A B ds)
    (down running : Bool) (z : β) (d : State r s)
    (initial : ChoiceRep p A ⟨ds,[],[],down,running,z⟩ d) :
    ∃ t next, t ≤ (2*choiceNodes ds)*(B+3*ds.sum+13)+3 ∧ Eval (choices p leaf) t d next ∧
      ChoiceRep p A ⟨ds,[],[],false,false,foldChoices f (ds.map List.range) [] z⟩ next := by
  obtain ⟨m,hi,hm⟩ := choice_init_eval p v A stable ds down running z d initial
  let R := fun c d => ChoiceRep p A c d ∧ ChoiceAdmitted ds c
  have had : R ⟨ds,[],[],true,true,z⟩ m := ⟨hm,by simp [ChoiceAdmitted]⟩
  have adv : ∀ c d, c.running = true → R c d →
      ∃ t next, t ≤ B+3*ds.sum+12 ∧ Eval (choiceBody p leaf) t d next ∧ R (choiceStep f c) next := by
    intro c d hc hr
    obtain ⟨t,next,ht,he,hh⟩ := choice_body_eval p v leaf f A stable B ds contract c d hc hr.1 hr.2
    exact ⟨t,next,ht,he,hh,choiceStep_admitted f ds c hr.2⟩
  obtain ⟨u,next,hu,he,hr⟩ := measuredWalk (choiceStep f) ChoiceCursor.running p.running
    (choiceBody p leaf) (B+3*ds.sum+12) R (fun _ _ h => h.1.1) adv _ _ _ m
    (choice_root f ds z).inductFrom rfl had
  refine ⟨2+u,next,?_,.seq hi he,hr.1⟩
  change u ≤ (2*choiceNodes ds)*(B+3*ds.sum+13)+1 at hu
  omega

#print axioms choice_body_eval
#print axioms choice_init_eval
#print axioms choices_eval
end GIR.Complexity.ProducerControl
