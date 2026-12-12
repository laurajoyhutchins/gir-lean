import FrozenContract
import GIR.Complexity.Composition.BooleanStackLowering
import GIR.Complexity.Composition.PolyTWordOutput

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

omit [DecidableEq K] [DecidableEq K'] in
@[simp] theorem stacks_apply (S : K → List Bool) (p : K) : reindexStacks k S (k p) = S p := by simp [reindexStacks]

private theorem stacks_update (S : K → List Bool) (p : K) (w : List Bool) :
    Function.update (reindexStacks k S) (k p) w = reindexStacks k (Function.update S p w) := by
  funext i
  obtain ⟨j,rfl⟩ := k.surjective i
  by_cases h : j = p
  · subst j; simp [reindexStacks]
  · rw [Function.update_of_ne (k.injective.ne h)]
    simp [reindexStacks,Function.update_of_ne h]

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

noncomputable def numbered (H : Host.FrIO) : Program where
  stackMax := Fintype.card Port - 1
  labelMax := Fintype.card H.Λ - 1
  stateMax := Fintype.card State - 1
  inputStack := numbering Port io io
  outputStack := numbering Port io io
  main := numbering H.Λ H.entry H.entry
  initialState := numbering State initial initial
  m i := reindex (numbering Port io) (numbering H.Λ H.entry) (numbering State initial)
    (lower (H.m ((numbering H.Λ H.entry).symm i)))

private theorem pack_empty (w : List Bool) (p : Port) :
    pack (withIO w (st [] [] [] [])) p = if p = io then w else [] := by
  rcases p with ⟨k,b⟩
  cases k with
  | none => cases b <;> simp [pack,io,withIO]
  | some k => cases b <;> cases k <;> simp [pack,io,withIO,st]

private theorem initial_cfg (H : Host.FrIO) (x : List Bool) :
    initList (numbered H).toFinTM2 x =
      cfg (numbering Port io) (numbering H.Λ H.entry) (numbering State initial)
        (packCfg ⟨some H.entry, none, withIO x (st [] [] [] [])⟩) := by
  classical
  unfold initList
  congr 1
  funext p
  change Fin (Fintype.card Port - 1 + 1) at p
  simp only [reindexStacks,packCfg,pack_empty]
  have h : (numbering Port io).symm p = io ↔ p = (numbered H).toFinTM2.k₀ := by
    change (numbering Port io).symm p = io ↔ p = numbering Port io io
    constructor
    · intro h; exact ((numbering Port io).apply_symm_apply p).symm.trans (congrArg (numbering Port io) h)
    · intro h; exact (congrArg (numbering Port io).symm h).trans ((numbering Port io).symm_apply_apply io)
  split
  · rename_i hp
    rw [ite_eq_left (h.mpr hp)]
    rfl
  · rename_i hp
    rw [ite_eq_right (fun e => hp (h.mp e))]
    rfl

private theorem halted_cfg (H : Host.FrIO) (y : List Bool) :
    haltList (numbered H).toFinTM2 y =
      cfg (numbering Port io) (numbering H.Λ H.entry) (numbering State initial)
        (packCfg ⟨none, none, withIO y (st [] [] [] [])⟩) := by
  classical
  unfold haltList
  congr 1
  funext p
  change Fin (Fintype.card Port - 1 + 1) at p
  simp only [reindexStacks,packCfg,pack_empty]
  have h : (numbering Port io).symm p = io ↔ p = (numbered H).toFinTM2.k₁ := by
    change (numbering Port io).symm p = io ↔ p = numbering Port io io
    constructor
    · intro h; exact ((numbering Port io).apply_symm_apply p).symm.trans (congrArg (numbering Port io) h)
    · intro h; exact (congrArg (numbering Port io).symm h).trans ((numbering Port io).symm_apply_apply io)
  split
  · rename_i hp
    rw [ite_eq_left (h.mpr hp)]
    rfl
  · rename_i hp
    rw [ite_eq_right (fun e => hp (h.mp e))]
    rfl

/-- A run of the actual host with Boolean input and output gives a run of
the numbered frozen machine in the same number of TM2 steps. -/
theorem halts_within (H : Host.FrIO) (x y : List Bool) (t : Nat)
    (h : H.Within (withIO x (st [] [] [] [])) t (withIO y (st [] [] [] []))) :
    HaltsWithin (numbered H) x y t := by
  obtain ⟨n,hn,hr⟩ := h
  have he := run_reindex (numbering Port io) (numbering H.Λ H.entry) (numbering State initial) (run_lower hr)
  refine ⟨⟨⟨n,?_⟩,hn⟩⟩
  rw [initial_cfg, show Option.map (haltList (numbered H).toFinTM2) (some y) = some (haltList (numbered H).toFinTM2 y) from rfl, halted_cfg]
  exact he.iterate

#print axioms stepAux_reindex
#print axioms run_reindex
#print axioms halts_within
end Groundwork.TM.ContractMachine
