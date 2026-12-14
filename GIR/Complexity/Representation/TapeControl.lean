import Mathlib.Computability.TuringMachine.StackTuringMachine

/-! Constructive enumeration of the intermediate control syntax and store.
The enumeration retains occurrences (including repeated subterms) and uses
the supplied label and store lists, rather than selecting an enumeration of
an ambient syntax type. -/
set_option autoImplicit false

namespace GIR.Complexity.TapeControl
open Turing

section DecidableControl
variable {K Λ σ : Type} {Γ : K → Type}
variable [DecidableEq K] [DecidableEq Λ] [Fintype σ] [DecidableEq σ]
  [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)]

/-- Structural equality compares the finite tables of all function-valued
fields; it does not compare functions using classical propositional equality. -/
def stackStmtDecidableEq : DecidableEq (TM2.Stmt Γ Λ σ) := fun a b => by
  induction a generalizing b <;> cases b
  case push.push k f q ih k' f' q' =>
    by_cases hk : k = k'
    · subst k'
      letI : Decidable (q = q') := ih q'
      exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
    · exact isFalse (fun h => hk (by cases h; rfl))
  case peek.peek k f q ih k' f' q' =>
    by_cases hk : k = k'
    · subst k'
      letI : Decidable (q = q') := ih q'
      exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
    · exact isFalse (fun h => hk (by cases h; rfl))
  case pop.pop k f q ih k' f' q' =>
    by_cases hk : k = k'
    · subst k'
      letI : Decidable (q = q') := ih q'
      exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
    · exact isFalse (fun h => hk (by cases h; rfl))
  case load.load f q ih f' q' =>
    letI : Decidable (q = q') := ih q'
    exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case branch.branch f q r ihq ihr f' q' r' =>
    letI : Decidable (q = q') := ihq q'
    letI : Decidable (r = r') := ihr r'
    exact decidable_of_iff' (f = f' ∧ q = q' ∧ r = r') (by simp)
  case goto.goto f f' =>
    exact decidable_of_iff' (f = f') (by simp)
  case halt.halt => exact isTrue rfl
  all_goals exact isFalse (by intro h; cases h)

/-- Equality of the finite function tables carried by stack actions. -/
def stackActDecidableEq (k : K) : DecidableEq (TM2to1.StAct K Γ σ k) := fun a b => by
  cases a <;> cases b
  case push.push f g => exact decidable_of_iff' (f = g) (by simp)
  case peek.peek f g => exact decidable_of_iff' (f = g) (by simp)
  case pop.pop f g => exact decidable_of_iff' (f = g) (by simp)
  all_goals exact isFalse (by intro h; cases h)

/-- Equality of generated intermediate labels, with dependent stack index
handled before comparing the associated stack action. -/
def stackLabelDecidableEq : DecidableEq (TM2to1.Λ' K Γ Λ σ) := fun a b => by
  letI : DecidableEq (TM2.Stmt Γ Λ σ) := stackStmtDecidableEq
  cases a <;> cases b
  case normal.normal l l' => exact decidable_of_iff' (l = l') (by simp)
  case ret.ret q q' => exact decidable_of_iff' (q = q') (by simp)
  case go.go k s q k' s' q' =>
    by_cases hk : k = k'
    · subst k'
      letI : DecidableEq (TM2to1.StAct K Γ σ k) := stackActDecidableEq k
      exact decidable_of_iff' (s = s' ∧ q = q') (by simp)
    · exact isFalse (fun h => hk (by cases h; rfl))
  all_goals exact isFalse (by intro h; cases h)

end DecidableControl

section DecidableTape
variable {Γ Λ σ : Type} [Fintype Γ] [DecidableEq Γ]
  [Fintype σ] [DecidableEq σ] [DecidableEq Λ]

/-- Compare TM1 instructions structurally and compare their functions
extensionally over the finite symbol and local-store domains. -/
def tapeStmtDecidableEq : DecidableEq (TM1.Stmt Γ Λ σ) := fun a b => by
  induction a generalizing b <;> cases b
  case move.move d q ih d' q' =>
    letI : Decidable (q = q') := ih q'
    letI : DecidableEq Dir := fun x y => by
      cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
    exact decidable_of_iff' (d = d' ∧ q = q') (by simp)
  case write.write f q ih f' q' =>
    letI : Decidable (q = q') := ih q'
    exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case load.load f q ih f' q' =>
    letI : Decidable (q = q') := ih q'
    exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case branch.branch f q r ihq ihr f' q' r' =>
    letI : Decidable (q = q') := ihq q'
    letI : Decidable (r = r') := ihr r'
    exact decidable_of_iff' (f = f' ∧ q = q' ∧ r = r') (by simp)
  case goto.goto f f' => exact decidable_of_iff' (f = f') (by simp)
  case halt.halt => exact isTrue rfl
  all_goals exact isFalse (by intro h; cases h)

end DecidableTape

section Stack
variable {K Λ σ : Type} {Γ : K → Type}

/-- Stack actions generate two intermediate control labels; other nodes
only contribute their recursively occurring actions. -/
def stackActions : TM2.Stmt Γ Λ σ → List (TM2to1.Λ' K Γ Λ σ)
  | .push k f q => .go k (.push f) q :: .ret q :: stackActions q
  | .peek k f q => .go k (.peek f) q :: .ret q :: stackActions q
  | .pop k f q => .go k (.pop f) q :: .ret q :: stackActions q
  | .load _ q => stackActions q
  | .branch _ q r => stackActions q ++ stackActions r
  | .goto _ | .halt => []

/-- Every normal label and every generated stack-action occurrence. -/
def stackLabels (M : Λ → TM2.Stmt Γ Λ σ) (labels : List Λ) :
    List (TM2to1.Λ' K Γ Λ σ) :=
  labels.flatMap fun l => .normal l :: stackActions (M l)

end Stack

section Tape
variable {Γ Λ σ : Type}

/-- Preorder traversal of the statement occurrences of the intermediate
single-tape program. No deduplication or equality of functions is needed. -/
def substatements : TM1.Stmt Γ Λ σ → List (TM1.Stmt Γ Λ σ)
  | Q@(.move _ q) => Q :: substatements q
  | Q@(.write _ q) => Q :: substatements q
  | Q@(.load _ q) => Q :: substatements q
  | Q@(.branch _ q r) => Q :: (substatements q ++ substatements r)
  | Q => [Q]

/-- Explicit control-state enumeration: syntax occurrences paired with
local store values, plus the halted control at each store value. -/
def states (M : Λ → TM1.Stmt Γ Λ σ) (labels : List Λ) (stores : List σ) :
    List (TM1to0.Λ' M) :=
  (none :: (labels.flatMap fun l => substatements (M l)).map some).flatMap
    fun q => stores.map fun v => (q,v)

/-- All jump targets of an intermediate statement lie in the enumerated labels. -/
def targetsIn (labels : List Λ) : TM1.Stmt Γ Λ σ → Prop
  | .move _ q | .write _ q | .load _ q => targetsIn labels q
  | .branch _ q r => targetsIn labels q ∧ targetsIn labels r
  | .goto f => ∀ a v, f a v ∈ labels
  | .halt => True

theorem substatements_self (q : TM1.Stmt Γ Λ σ) : q ∈ substatements q := by
  cases q <;> simp [substatements]

theorem substatements_trans {q r : TM1.Stmt Γ Λ σ} (h : q ∈ substatements r) :
    ∀ t ∈ substatements q, t ∈ substatements r := by
  induction r <;> simp only [substatements, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  case move d r ih =>
    rcases h with rfl | h
    · exact fun _ ht => ht
    · exact fun t ht => List.mem_cons_of_mem _ (ih h t ht)
  case write f r ih =>
    rcases h with rfl | h
    · exact fun _ ht => ht
    · exact fun t ht => List.mem_cons_of_mem _ (ih h t ht)
  case load f r ih =>
    rcases h with rfl | h
    · exact fun _ ht => ht
    · exact fun t ht => List.mem_cons_of_mem _ (ih h t ht)
  case branch f r s ihr ihs =>
    rcases h with rfl | h | h
    · exact fun _ ht => ht
    · exact fun t ht => List.mem_cons_of_mem _ (List.mem_append_left _ (ihr h t ht))
    · exact fun t ht => List.mem_cons_of_mem _ (List.mem_append_right _ (ihs h t ht))
  case goto => subst q; exact fun _ ht => ht
  case halt => subst q; exact fun _ ht => ht

theorem targets_substatement (labels : List Λ) {q r : TM1.Stmt Γ Λ σ}
    (h : q ∈ substatements r) (hr : targetsIn labels r) : targetsIn labels q := by
  induction r <;> simp only [substatements, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  case move d r ih => rcases h with rfl | h; exact hr; exact ih h hr
  case write f r ih => rcases h with rfl | h; exact hr; exact ih h hr
  case load f r ih => rcases h with rfl | h; exact hr; exact ih h hr
  case branch f r s ihr ihs => rcases h with rfl | h | h; exact hr; exact ihr h hr.1; exact ihs h hr.2
  case goto => subst q; exact hr
  case halt => subst q; exact hr

private theorem state_none (M : Λ → TM1.Stmt Γ Λ σ) (labels : List Λ) (stores : List σ)
    (hv : ∀ v, v ∈ stores) (v : σ) : (none,v) ∈ states M labels stores := by
  unfold states
  exact List.mem_flatMap.mpr ⟨none, List.mem_cons_self, List.mem_map.mpr ⟨v,hv v,rfl⟩⟩

private theorem state_some (M : Λ → TM1.Stmt Γ Λ σ) (labels : List Λ) (stores : List σ)
    (hv : ∀ v, v ∈ stores) {q : TM1.Stmt Γ Λ σ} {l : Λ}
    (hl : l ∈ labels) (hq : q ∈ substatements (M l)) (v : σ) :
    (some q,v) ∈ states M labels stores := by
  unfold states
  exact List.mem_flatMap.mpr ⟨some q, List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨q, List.mem_flatMap.mpr ⟨l,hl,hq⟩,rfl⟩),
    List.mem_map.mpr ⟨v,hv v,rfl⟩⟩

private theorem state_some_inv (M : Λ → TM1.Stmt Γ Λ σ) (labels : List Λ) (stores : List σ)
    {q : TM1.Stmt Γ Λ σ} {v : σ} (h : (some q,v) ∈ states M labels stores) :
    ∃ l ∈ labels, q ∈ substatements (M l) := by
  unfold states at h
  obtain ⟨o,ho,h⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,he⟩ := List.mem_map.mp h
  have h' : o = some q := congrArg Prod.fst he
  subst o
  rcases List.mem_cons.mp ho with h | h
  · contradiction
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact List.mem_flatMap.mp hr

private theorem aux_closed (M : Λ → TM1.Stmt Γ Λ σ) (labels : List Λ) (stores : List σ)
    (hv : ∀ v, v ∈ stores) (ht : ∀ l ∈ labels, targetsIn labels (M l))
    (a : Γ) {l : Λ} (hl : l ∈ labels) (q : TM1.Stmt Γ Λ σ)
    (hq : q ∈ substatements (M l)) (v : σ) :
    (TM1to0.trAux M a q v).1 ∈ states M labels stores := by
  have htarget := targets_substatement labels hq (ht l hl)
  have hsub := substatements_trans hq
  clear hq
  induction q generalizing v with
  | move d q ih => exact state_some M labels stores hv hl (hsub _ (by simp [substatements, substatements_self])) v
  | write f q ih => exact state_some M labels stores hv hl (hsub _ (by simp [substatements, substatements_self])) v
  | load f q ih => exact ih (f a v) htarget (fun r hr => hsub r (by simp [substatements,hr]))
  | branch f q r ihq ihr =>
    cases h : f a v
    · simp only [TM1to0.trAux,h,Bool.cond_false]
      exact ihr v htarget.2 (fun t ht => hsub t (by simp [substatements,ht]))
    · simp only [TM1to0.trAux,h,Bool.cond_true]
      exact ihq v htarget.1 (fun t ht => hsub t (by simp [substatements,ht]))
  | goto f => exact state_some M labels stores hv (htarget a v) (substatements_self _) v
  | halt => exact state_none M labels stores hv v

variable [Inhabited Λ] [Inhabited σ]

/-- The generated control list contains the initial state and is closed
under every actual single-tape transition. -/
theorem states_support (M : Λ → TM1.Stmt Γ Λ σ) (labels : List Λ) (stores : List σ)
    (hd : default ∈ labels) (hv : ∀ v, v ∈ stores) (ht : ∀ l ∈ labels, targetsIn labels (M l)) :
    TM0.Supports (TM1to0.tr M) {q | q ∈ states M labels stores} := by
  constructor
  · exact state_some M labels stores hv hd (substatements_self _) default
  · intro q a q' s hstep hq
    rcases q with ⟨_ | q,v⟩
    · simp [TM1to0.tr] at hstep
    · obtain ⟨l,hl,hq'⟩ := state_some_inv M labels stores hq
      change some (TM1to0.trAux M a q v) = some (q',s) at hstep
      have he := congrArg Prod.fst (Option.some.inj hstep)
      change (TM1to0.trAux M a q v).1 = q' at he
      rw [← he]
      exact aux_closed M labels stores hv ht a hl q hq' v

end Tape

section StackClosure
open TM2to1
variable {K Λ σ : Type} {Γ : K → Type}
variable (M : Λ → TM2.Stmt Γ Λ σ) (labels : List Λ)

theorem normal_mem {l : Λ} (hl : l ∈ labels) :
    Λ'.normal l ∈ stackLabels M labels :=
  List.mem_flatMap.mpr ⟨l,hl,List.mem_cons_self⟩

private theorem action_mem {l : Λ} (hl : l ∈ labels)
    {a : Λ' K Γ Λ σ} (ha : a ∈ stackActions (M l)) :
    a ∈ stackLabels M labels :=
  List.mem_flatMap.mpr ⟨l,hl,List.mem_cons_of_mem _ ha⟩

private theorem normal_targets (S : List (Λ' K Γ Λ σ))
    (hn : ∀ l : Λ, Λ'.normal l ∈ S) (q : TM2.Stmt Γ Λ σ)
    (hs : ∀ a ∈ stackActions q, a ∈ S) : targetsIn S (trNormal q) := by
  induction q with
  | push k f q ih => exact fun _ _ => hs _ List.mem_cons_self
  | peek k f q ih => exact fun _ _ => hs _ List.mem_cons_self
  | pop k f q ih => exact fun _ _ => hs _ List.mem_cons_self
  | load f q ih => exact ih (fun a ha => hs a ha)
  | branch f q r ihq ihr =>
    exact ⟨ihq (fun a ha => hs a (List.mem_append_left _ ha)),
      ihr (fun a ha => hs a (List.mem_append_right _ ha))⟩
  | goto f => exact fun _ v => hn (f v)
  | halt => trivial

variable [DecidableEq K]

private theorem go_targets (S : List (Λ' K Γ Λ σ)) {k : K}
    (s : StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ)
    (hg : Λ'.go k s q ∈ S) (hr : Λ'.ret q ∈ S) :
    targetsIn S (tr M (.go k s q)) := by
  cases s <;> simp [tr, trStAct, targetsIn, hg, hr]

private theorem action_targets (S : List (Λ' K Γ Λ σ))
    (hn : ∀ l : Λ, Λ'.normal l ∈ S) (q : TM2.Stmt Γ Λ σ)
    (hs : ∀ a ∈ stackActions q, a ∈ S) :
    ∀ a ∈ stackActions q, targetsIn S (tr M a) := by
  induction q with
  | push k f q ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact go_targets M S _ _ (hs _ List.mem_cons_self) (hs _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨normal_targets S hn q (fun t ht => hs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))), fun _ _ => hs _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · exact ih (fun t ht => hs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))) a ha
  | peek k f q ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact go_targets M S _ _ (hs _ List.mem_cons_self) (hs _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨normal_targets S hn q (fun t ht => hs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))), fun _ _ => hs _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · exact ih (fun t ht => hs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))) a ha
  | pop k f q ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact go_targets M S _ _ (hs _ List.mem_cons_self) (hs _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨normal_targets S hn q (fun t ht => hs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))), fun _ _ => hs _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · exact ih (fun t ht => hs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))) a ha
  | load f q ih => exact ih hs
  | branch f q r ihq ihr =>
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ihq (fun t ht => hs t (List.mem_append_left _ ht)) a ha
    · exact ihr (fun t ht => hs t (List.mem_append_right _ ht)) a ha
  | goto f => simp [stackActions]
  | halt => simp [stackActions]

/-- Every jump in the generated intermediate program stays within the
enumeration of stack actions and normal labels. -/
theorem stackLabels_targets (hall : ∀ l, l ∈ labels) :
    ∀ a ∈ stackLabels M labels, targetsIn (stackLabels M labels) (tr M a) := by
  intro a ha
  obtain ⟨l,hl,ha⟩ := List.mem_flatMap.mp ha
  have hn := fun l => normal_mem M labels (hall l)
  have hs := fun t ht => action_mem M labels hl (a := t) ht
  rcases List.mem_cons.mp ha with rfl | ha
  · exact normal_targets _ hn (M l) hs
  · exact action_targets M _ hn (M l) hs a ha

end StackClosure

#print axioms states_support
#print axioms stackLabels_targets
end GIR.Complexity.TapeControl
