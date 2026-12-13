import GIR.Contract.Specification
import GIR.Complexity.Composition.BooleanStackLowering
import GIR.Complexity.Composition.PolyTWordOutput
import Mathlib.Tactic.FinCases

/-! Number the actual finite Boolean-stack fragment without introducing a
new execution model. Each renumbering is a bijection on finite types. -/
namespace Groundwork.TM.ContractMachine
open Turing GIR.Contract.V1 BooleanStackLowering

section Reindex
variable {K K' Λ Λ' σ σ' : Type} [DecidableEq K] [DecidableEq K']
variable (k : K ≃ K') (l : Λ ≃ Λ') (v : σ ≃ σ')

def reindex : TM2.Stmt (fun _ : K => Bool) Λ σ → TM2.Stmt (fun _ : K' => Bool) Λ' σ'
  | .push p f q => .push (k p) (fun z => f (v.symm z)) (reindex q)
  | .peek p f q => .peek (k p) (fun z b => v (f (v.symm z) b)) (reindex q)
  | .pop p f q => .pop (k p) (fun z b => v (f (v.symm z) b)) (reindex q)
  | .load f q => .load (fun z => v (f (v.symm z))) (reindex q)
  | .branch p q r => .branch (fun z => p (v.symm z)) (reindex q) (reindex r)
  | .goto f => .goto (fun z => l (f (v.symm z)))
  | .halt => .halt

def reindexStacks (S : K → List Bool) : K' → List Bool := fun p => S (k.symm p)

def cfg (c : TM2.Cfg (fun _ : K => Bool) Λ σ) : TM2.Cfg (fun _ : K' => Bool) Λ' σ' :=
  ⟨c.l.map l,v c.var,reindexStacks k c.stk⟩

@[simp] theorem stacks_apply (S : K → List Bool) (p : K) : reindexStacks k S (k p) = S p := by simp [reindexStacks]

private theorem stacks_update (S : K → List Bool) (p : K) (w : List Bool) :
    Function.update (reindexStacks k S) (k p) w = reindexStacks k (Function.update S p w) := by
  funext i
  obtain ⟨j,rfl⟩ := k.surjective i
  by_cases h : j = p
  · subst j; simp [reindexStacks]
  · rw [Function.update_of_ne (k.injective.ne h)]
    simp [reindexStacks,Function.update_of_ne h]

omit [DecidableEq K] [DecidableEq K'] in
theorem stepAux_reindex (q : TM2.Stmt (fun _ : K => Bool) Λ σ) (a : σ) (S : K → List Bool) :
    TM2.stepAux (reindex k l v q) (v a) (reindexStacks k S) = cfg k l v (TM2.stepAux q a S) := by
  induction q generalizing a S with
  | push p f q ih => simp only [reindex,TM2.stepAux,Equiv.symm_apply_apply,stacks_apply,stacks_update]; exact ih _ _
  | peek p f q ih => simp only [reindex,TM2.stepAux,Equiv.symm_apply_apply,stacks_apply]; exact ih _ _
  | pop p f q ih => simp only [reindex,TM2.stepAux,Equiv.symm_apply_apply,stacks_apply,stacks_update]; exact ih _ _
  | load f q ih => simp only [reindex,TM2.stepAux,Equiv.symm_apply_apply]; exact ih _ _
  | branch p q r ihq ihr => simp only [reindex,TM2.stepAux,Equiv.symm_apply_apply,ihq,ihr]; cases p a <;> rfl
  | goto f => simp [reindex,TM2.stepAux,cfg]
  | halt => rfl

theorem run_reindex {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ} :
    ∀ {n : Nat} {a b : TM2.Cfg (fun _ : K => Bool) Λ σ}, Run (TM2.step M) a n b →
      Run (TM2.step fun i => reindex k l v (M (l.symm i))) (cfg k l v a) n (cfg k l v b)
  | 0, _, _, h => by cases h; rfl
  | n+1, ⟨none,a,S⟩, b, ⟨c,hc,_⟩ => by simp [TM2.step] at hc
  | n+1, ⟨some i,a,S⟩, b, ⟨c,hc,h⟩ => by
    refine ⟨cfg k l v c, ?_, run_reindex h⟩
    simp only [TM2.step,Option.some.injEq] at hc
    simp only [cfg,Option.map_some,TM2.step,Equiv.symm_apply_apply,stepAux_reindex,hc]
end Reindex

noncomputable def numbering (A : Type) [Fintype A] (a : A) : A ≃ Fin (Fintype.card A - 1 + 1) :=
  (Fintype.equivFin A).trans (finCongr (by have h : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩; omega))

abbrev State := Local (Option Sym)
abbrev io : Port := (none,false)
abbrev initial : State := (none,none)

/-- The only data needed for finite renumbering are three explicit
bijections. No choice or Fintype enumeration is performed here. -/
def numberedWith (H : Host.FrIO) {km lm vm : Nat}
    (k : Port ≃ Fin (km + 1)) (l : H.Λ ≃ Fin (lm + 1)) (v : State ≃ Fin (vm + 1)) : Program where
  stackMax := km
  labelMax := lm
  stateMax := vm
  inputStack := k io
  outputStack := k io
  main := l H.entry
  initialState := v initial
  m i := reindex k l v (lower (H.m (l.symm i)))

/-- Historical numbering is retained as the special case used by the
existing acceptance proof. -/
noncomputable def numbered (H : Host.FrIO) : Program :=
  numberedWith H (numbering Port io) (numbering H.Λ H.entry) (numbering State initial)

private theorem pack_empty (w : List Bool) (p : Port) :
    pack (withIO w (st [] [] [] [])) p = if p = io then w else [] := by
  rcases p with ⟨k,b⟩
  cases k with
  | none => cases b <;> simp [pack,io,withIO]
  | some k => cases b <;> cases k <;> simp [pack,io,withIO,st]

private theorem initial_cfg (H : Host.FrIO) {km lm vm : Nat}
    (k : Port ≃ Fin (km + 1)) (l : H.Λ ≃ Fin (lm + 1)) (v : State ≃ Fin (vm + 1)) (x : List Bool) :
    initList (numberedWith H k l v).toFinTM2 x =
      cfg k l v
        (packCfg ⟨some H.entry, none, withIO x (st [] [] [] [])⟩) := by
  classical
  unfold initList
  congr 1
  funext p
  change Fin (km + 1) at p
  simp only [reindexStacks,packCfg,pack_empty]
  have h : k.symm p = io ↔ p = (numberedWith H k l v).toFinTM2.k₀ := by
    change k.symm p = io ↔ p = k io
    constructor
    · intro h; exact (k.apply_symm_apply p).symm.trans (congrArg k h)
    · intro h; exact (congrArg k.symm h).trans (k.symm_apply_apply io)
  split
  · rename_i hp
    rw [ite_eq_left (h.mpr hp)]
    rfl
  · rename_i hp
    rw [ite_eq_right (fun e => hp (h.mp e))]
    rfl

private theorem halted_cfg (H : Host.FrIO) {km lm vm : Nat}
    (k : Port ≃ Fin (km + 1)) (l : H.Λ ≃ Fin (lm + 1)) (v : State ≃ Fin (vm + 1)) (y : List Bool) :
    haltList (numberedWith H k l v).toFinTM2 y =
      cfg k l v
        (packCfg ⟨none, none, withIO y (st [] [] [] [])⟩) := by
  classical
  unfold haltList
  congr 1
  funext p
  change Fin (km + 1) at p
  simp only [reindexStacks,packCfg,pack_empty]
  have h : k.symm p = io ↔ p = (numberedWith H k l v).toFinTM2.k₁ := by
    change k.symm p = io ↔ p = k io
    constructor
    · intro h; exact (k.apply_symm_apply p).symm.trans (congrArg k h)
    · intro h; exact (congrArg k.symm h).trans (k.symm_apply_apply io)
  split
  · rename_i hp
    rw [ite_eq_left (h.mpr hp)]
    rfl
  · rename_i hp
    rw [ite_eq_right (fun e => hp (h.mp e))]
    rfl

/-- A run of the actual host with Boolean input and output gives a run of
the numbered frozen machine in the same number of TM2 steps. -/
theorem halts_within_numberedWith (H : Host.FrIO) {km lm vm : Nat}
    (k : Port ≃ Fin (km + 1)) (l : H.Λ ≃ Fin (lm + 1)) (v : State ≃ Fin (vm + 1)) (x y : List Bool) (t : Nat)
    (h : H.Within (withIO x (st [] [] [] [])) t (withIO y (st [] [] [] []))) :
    HaltsWithin (numberedWith H k l v) x y t := by
  obtain ⟨n,hn,hr⟩ := h
  have he := run_reindex k l v (run_lower hr)
  refine ⟨⟨⟨n,?_⟩,hn⟩⟩
  rw [initial_cfg, show Option.map (haltList (numberedWith H k l v).toFinTM2) (some y) = some (haltList (numberedWith H k l v).toFinTM2 y) from rfl, halted_cfg]
  exact he.iterate

/-- The original theorem is the same generic run transport instantiated
with the historical finite-type numbering. -/
theorem halts_within (H : Host.FrIO) (x y : List Bool) (t : Nat)
    (h : H.Within (withIO x (st [] [] [] [])) t (withIO y (st [] [] [] []))) :
    HaltsWithin (numbered H) x y t :=
  halts_within_numberedWith H (numbering Port io) (numbering H.Λ H.entry)
    (numbering State initial) x y t h

private def portCode : Port → Fin 10
  | (none, false) => 0
  | (none, true) => 1
  | (some .main, false) => 2
  | (some .main, true) => 3
  | (some .a, false) => 4
  | (some .a, true) => 5
  | (some .b, false) => 6
  | (some .b, true) => 7
  | (some .cnt, false) => 8
  | (some .cnt, true) => 9

private def portDecode (i : Fin 10) : Port :=
  match i.val with
  | 0 => (none, false)
  | 1 => (none, true)
  | 2 => (some .main, false)
  | 3 => (some .main, true)
  | 4 => (some .a, false)
  | 5 => (some .a, true)
  | 6 => (some .b, false)
  | 7 => (some .b, true)
  | 8 => (some .cnt, false)
  | _ => (some .cnt, true)

/-- Explicit, executable enumeration of the fixed port alphabet. -/
def portNumbering : Port ≃ Fin 10 where
  toFun := portCode
  invFun := portDecode
  left_inv := by
    rintro ⟨k, b⟩
    cases k with
    | none => cases b <;> rfl
    | some k => cases k <;> cases b <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

private def stateCode : State → Fin 15
  | (none, none) => 0
  | (none, some false) => 1
  | (none, some true) => 2
  | (some .L, none) => 3
  | (some .L, some false) => 4
  | (some .L, some true) => 5
  | (some .R, none) => 6
  | (some .R, some false) => 7
  | (some .R, some true) => 8
  | (some (.bit false), none) => 9
  | (some (.bit false), some false) => 10
  | (some (.bit false), some true) => 11
  | (some (.bit true), none) => 12
  | (some (.bit true), some false) => 13
  | (some (.bit true), some true) => 14

private def stateDecode (i : Fin 15) : State :=
  match i.val with
  | 0 => (none, none)
  | 1 => (none, some false)
  | 2 => (none, some true)
  | 3 => (some .L, none)
  | 4 => (some .L, some false)
  | 5 => (some .L, some true)
  | 6 => (some .R, none)
  | 7 => (some .R, some false)
  | 8 => (some .R, some true)
  | 9 => (some (.bit false), none)
  | 10 => (some (.bit false), some false)
  | 11 => (some (.bit false), some true)
  | 12 => (some (.bit true), none)
  | 13 => (some (.bit true), some false)
  | _ => (some (.bit true), some true)

/-- Explicit, executable enumeration of the fixed state alphabet. -/
def stateNumbering : State ≃ Fin 15 where
  toFun := stateCode
  invFun := stateDecode
  left_inv := by
    rintro ⟨s, b⟩
    rcases b with _ | (_ | _)
    all_goals
      rcases s with _ | s
      · rfl
      · cases s with
        | L => rfl
        | R => rfl
        | bit b => cases b <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- With a constructive label equivalence, all three reindexings are
executable. The 10 Boolean ports include the unused second I/O port. -/
def numberedConstructive (H : Host.FrIO) {lm : Nat}
    (labels : H.Λ ≃ Fin (lm + 1)) : Program :=
  numberedWith H portNumbering labels stateNumbering

theorem halts_within_constructive (H : Host.FrIO) {lm : Nat}
    (labels : H.Λ ≃ Fin (lm + 1)) (x y : List Bool) (t : Nat)
    (h : H.Within (withIO x (st [] [] [] [])) t (withIO y (st [] [] [] []))) :
    HaltsWithin (numberedConstructive H labels) x y t :=
  halts_within_numberedWith H portNumbering labels stateNumbering x y t h

#print axioms stepAux_reindex
#print axioms run_reindex
#print axioms halts_within
#print axioms halts_within_constructive
end Groundwork.TM.ContractMachine
