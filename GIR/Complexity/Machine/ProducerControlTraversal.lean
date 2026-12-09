import GIR.Complexity.Machine.ProducerControl

/-! Proof-side loop-boundary projection. No runtime tree or work list is
constructed. The actual bit-instruction refinement of each body transition
is a separate obligation. -/
namespace GIR.Complexity.ProducerControl
open GIR.Counting

structure MaskCursor (β : Type) where
  remaining : Nat
  cap : Nat
  path : List Bool
  down : Bool
  running : Bool
  acc : β

def maskStep (f : List Bool → β → β) (c : MaskCursor β) : MaskCursor β :=
  if c.down then
    match c.remaining with
    | 0 => { c with down := false, acc := f c.path.reverse c.acc }
    | n+1 => { c with remaining := n, path := false::c.path }
  else
    match c.path with
    | [] => { c with running := false }
    | true::pre => { c with remaining := c.remaining+1, cap := c.cap+1, path := pre }
    | false::pre => match c.cap with
      | 0 => { c with remaining := c.remaining+1, path := pre }
      | cap+1 => { c with cap := cap, path := true::pre, down := true }

/-- A finite, ordered walk of any deterministic guarded cursor. The
same constructors, concatenation and elimination rule serve both DFS
controllers; their different traversal orders are proved separately. -/
inductive FiniteCursorWalk {α : Type*} (step : α → α) (running : α → Bool) :
    Nat → α → α → Prop
  | nil (c) : FiniteCursorWalk step running 0 c c
  | cons {n c d} : running c = true → FiniteCursorWalk step running n (step c) d →
      FiniteCursorWalk step running (n+1) c d

theorem FiniteCursorWalk.trans {α : Type*} {step : α → α} {running : α → Bool}
    {n m : Nat} {a b c : α}
    (h : FiniteCursorWalk step running n a b)
    (k : FiniteCursorWalk step running m b c) :
    FiniteCursorWalk step running (n+m) a c := by
  induction h with
  | nil => simpa using k
  | @cons n a b hg ht ih =>
    simpa only [Nat.succ_add] using FiniteCursorWalk.cons hg (ih k)

theorem FiniteCursorWalk.inductFrom {α : Type*} {step : α → α} {running : α → Bool}
    {n : Nat} {a b : α} (h : FiniteCursorWalk step running n a b)
    (P : Nat → α → Prop) (h0 : P 0 b)
    (hs : ∀ k c, running c = true → P k (step c) → P (k+1) c) : P n a := by
  induction h with
  | nil => exact h0
  | cons hg _ ih => exact hs _ _ hg (ih h0)

abbrev MaskWalk (f : List Bool → β → β) :=
  FiniteCursorWalk (maskStep f) MaskCursor.running

/-- A complete subtree returns to its parent boundary, with the same
width, cap, and reversed prefix, and the exact ordered callback fold. -/
theorem mask_subtree (f : List Bool → β → β) (n cap : Nat)
    (pre : List Bool) (z : β) :
    ∃ t, t+1 = 2*maskNodeCount n cap ∧
      MaskWalk f t ⟨n,cap,pre,true,true,z⟩
        ⟨n,cap,pre,false,true,foldMasks f n cap pre z⟩ := by
  induction n generalizing cap pre z with
  | zero => exact ⟨1,rfl,.cons rfl (.nil _)⟩
  | succ n ih =>
    let z' := foldMasks f n cap (false::pre) z
    obtain ⟨tf,hf,wf⟩ := ih cap (false::pre) z
    have enter : MaskWalk f 1 ⟨n+1,cap,pre,true,true,z⟩
        ⟨n,cap,false::pre,true,true,z⟩ := .cons rfl (.nil _)
    have left := enter.trans wf
    change MaskWalk f (1+tf) _ ⟨n,cap,false::pre,false,true,z'⟩ at left
    cases cap with
    | zero =>
      have exit : MaskWalk f 1 ⟨n,0,false::pre,false,true,z'⟩
          ⟨n+1,0,pre,false,true,z'⟩ := .cons rfl (.nil _)
      refine ⟨1+tf+1, ?_, ?_⟩
      · simp only [maskNodeCount,ite_true,Nat.add_zero] at ⊢; omega
      · simpa [foldMasks,z'] using left.trans exit
    | succ cap =>
      have next : MaskWalk f 1 ⟨n,cap+1,false::pre,false,true,z'⟩
          ⟨n,cap,true::pre,true,true,z'⟩ := .cons rfl (.nil _)
      obtain ⟨tt,ht,wt⟩ := ih cap (true::pre) z'
      have exit : MaskWalk f 1 ⟨n,cap,true::pre,false,true,foldMasks f n cap (true::pre) z'⟩
          ⟨n+1,cap+1,pre,false,true,foldMasks f n cap (true::pre) z'⟩ := .cons rfl (.nil _)
      refine ⟨1+tf+1+tt+1, ?_, ?_⟩
      · simp only [maskNodeCount,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at ⊢; omega
      · simpa [foldMasks,z'] using ((left.trans next).trans wt).trans exit

/-- The root consumes exactly twice the admitted tree-node count in body
iterations, including the final stop. No rejected leaf is visited. -/
theorem mask_root (f : List Bool → β → β) (n cap : Nat) (z : β) :
    MaskWalk f (2*maskNodeCount n cap) ⟨n,cap,[],true,true,z⟩
      ⟨n,cap,[],false,false,foldMasks f n cap [] z⟩ := by
  obtain ⟨t,ht,hw⟩ := mask_subtree f n cap [] z
  have stop : MaskWalk f 1 ⟨n,cap,[],false,true,foldMasks f n cap [] z⟩
      ⟨n,cap,[],false,false,foldMasks f n cap [] z⟩ := .cons rfl (.nil _)
  rw [← ht]
  exact hw.trans stop

#print axioms FiniteCursorWalk.trans
#print axioms FiniteCursorWalk.inductFrom
#print axioms mask_subtree
#print axioms mask_root

structure ChoiceCursor (β : Type) where
  remaining : List Nat
  budget : List Nat
  digits : List Nat
  down : Bool
  running : Bool
  acc : β

def choiceStep (f : List Nat → β → β) (c : ChoiceCursor β) : ChoiceCursor β :=
  if c.down then
    match c.remaining with
    | [] => {c with down := false, acc := f c.digits.reverse c.acc}
    | 0::_ => {c with down := false}
    | (m+1)::ds => {c with remaining := ds, budget := m::c.budget, digits := 0::c.digits}
  else
    match c.budget, c.digits with
    | [],_ => {c with running := false}
    | 0::bs,d::pre => {c with remaining := (d+1)::c.remaining, budget := bs, digits := pre}
    | (m+1)::bs,d::pre => {c with budget := m::bs, digits := (d+1)::pre, down := true}
    | _,[] => {c with running := false}

abbrev ChoiceWalk (f : List Nat → β → β) :=
  FiniteCursorWalk (choiceStep f) ChoiceCursor.running

def choiceNodes : List Nat → Nat
  | [] => 1
  | m::ds => 1+m*choiceNodes ds

/-- Proof-side ordered suffix fold at a live radix frame. -/
def digitFold (f : List Nat → β → β) (ds : List Nat) (pre : List Nat) :
    Nat → Nat → β → β
  | 0,_,z => z
  | m+1,d,z => digitFold f ds pre m (d+1)
      (foldChoices f (ds.map List.range) (d::pre) z)

theorem digitFold_range' (f : List Nat → β → β) (ds pre : List Nat) (m d : Nat) (z : β) :
    digitFold f ds pre m d z = (List.range' d m).foldl
      (fun a v => foldChoices f (ds.map List.range) (v::pre) a) z := by
  induction m generalizing d z with
  | zero => rfl
  | succ m ih => rw [digitFold, List.range'_succ, List.foldl_cons, ih]

theorem digitFold_range (f : List Nat → β → β) (ds pre : List Nat) (m : Nat) (z : β) :
    digitFold f ds pre m 0 z = foldChoices f ((m::ds).map List.range) pre z := by
  rw [digitFold_range', ← List.range_eq_range', List.map_cons, foldChoices]

/-- Process a live frame with m+1 alternatives beginning at digit d.
The induction premise is the smaller-depth subtree theorem, not an
assumption about arbitrary repeated callbacks. -/
theorem choice_frame (f : List Nat → β → β) (ds : List Nat)
    (subtree : ∀ bs pre z, ∃ t, t+1 = 2*choiceNodes ds ∧
      ChoiceWalk f t ⟨ds,bs,pre,true,true,z⟩
        ⟨ds,bs,pre,false,true,foldChoices f (ds.map List.range) pre z⟩)
    (m d : Nat) (bs pre : List Nat) (z : β) :
    ∃ t, t = 2*(m+1)*choiceNodes ds ∧
      ChoiceWalk f t ⟨ds,m::bs,d::pre,true,true,z⟩
        ⟨(d+m+1)::ds,bs,pre,false,true,digitFold f ds pre (m+1) d z⟩ := by
  induction m generalizing d z with
  | zero =>
    obtain ⟨t,ht,hw⟩ := subtree (0::bs) (d::pre) z
    have e : ChoiceWalk f 1 ⟨ds,0::bs,d::pre,false,true,foldChoices f (ds.map List.range) (d::pre) z⟩
        ⟨(d+1)::ds,bs,pre,false,true,foldChoices f (ds.map List.range) (d::pre) z⟩ := .cons rfl (.nil _)
    refine ⟨t+1,?_,?_⟩
    · simp; omega
    · simpa [digitFold] using hw.trans e
  | succ m ih =>
    let z' := foldChoices f (ds.map List.range) (d::pre) z
    obtain ⟨t,ht,hw⟩ := subtree ((m+1)::bs) (d::pre) z
    have e : ChoiceWalk f 1 ⟨ds,(m+1)::bs,d::pre,false,true,z'⟩
        ⟨ds,m::bs,(d+1)::pre,true,true,z'⟩ := .cons rfl (.nil _)
    obtain ⟨u,hu,hv⟩ := ih (d+1) z'
    refine ⟨t+1+u,?_,?_⟩
    · rw [hu,show 2*(m+1+1)*choiceNodes ds = 2*(m+1)*choiceNodes ds+2*choiceNodes ds by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]]
      omega
    · have he : d+1+m+1 = d+(m+1)+1 := by omega
      rw [he] at hv
      exact (hw.trans e).trans hv

theorem choice_subtree (f : List Nat → β → β) (ds bs pre : List Nat) (z : β) :
    ∃ t, t+1 = 2*choiceNodes ds ∧
      ChoiceWalk f t ⟨ds,bs,pre,true,true,z⟩
        ⟨ds,bs,pre,false,true,foldChoices f (ds.map List.range) pre z⟩ := by
  induction ds generalizing bs pre z with
  | nil => exact ⟨1,rfl,.cons rfl (.nil _)⟩
  | cons m ds ih =>
    cases m with
    | zero =>
      refine ⟨1,by simp [choiceNodes],?_⟩
      exact .cons rfl (.nil _)
    | succ m =>
      have e : ChoiceWalk f 1 ⟨(m+1)::ds,bs,pre,true,true,z⟩
          ⟨ds,m::bs,0::pre,true,true,z⟩ := .cons rfl (.nil _)
      obtain ⟨t,ht,hw⟩ := choice_frame f ds ih m 0 bs pre z
      refine ⟨1+t,?_,?_⟩
      · rw [ht,choiceNodes,Nat.mul_assoc]; omega
      · rw [digitFold_range] at hw
        simpa using e.trans hw

theorem choice_root (f : List Nat → β → β) (ds : List Nat) (z : β) :
    ChoiceWalk f (2*choiceNodes ds) ⟨ds,[],[],true,true,z⟩
      ⟨ds,[],[],false,false,foldChoices f (ds.map List.range) [] z⟩ := by
  obtain ⟨t,ht,hw⟩ := choice_subtree f ds [] [] z
  have stop : ChoiceWalk f 1 ⟨ds,[],[],false,true,foldChoices f (ds.map List.range) [] z⟩
      ⟨ds,[],[],false,false,foldChoices f (ds.map List.range) [] z⟩ := .cons rfl (.nil _)
  rw [← ht]
  exact hw.trans stop

#print axioms choice_frame
#print axioms choice_subtree
#print axioms choice_root
end GIR.Complexity.ProducerControl
