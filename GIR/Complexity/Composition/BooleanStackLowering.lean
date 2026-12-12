import ToTuring.Machine.Lift

/-! Boolean-only lowering of the existing symbolic work stacks. Each Sym
stack uses two synchronized Boolean stacks. Each source statement is
translated into a fixed finite statement tree, so the TM2 step count is
preserved. The external I/O stack is left unencoded. -/
namespace Groundwork.TM.BooleanStackLowering
open Turing
abbrev Port := Option Stk × Bool
abbrev Bits (_ : Port) := Bool
abbrev Local (σ : Type) := σ × Option Bool

def low : Sym → Bool
  | .bit _ => false
  | .L | .R => true

def high : Sym → Bool
  | .bit b => b
  | .L => false
  | .R => true

def symbol (a b : Bool) : Sym := if a then (if b then .R else .L) else .bit b

def decode (a b : Option Bool) : Option Sym := a.bind fun a => b.map (symbol a)

@[simp] theorem symbol_low_high (s : Sym) : symbol (low s) (high s) = s := by
  cases s <;> rfl

@[simp] theorem decode_heads (xs : List Sym) :
    decode (xs.map low).head? (xs.map high).head? = xs.head? := by
  cases xs <;> simp [decode]

def pack (S : ∀ k, List (Γio k)) : Port → List Bool
  | (none, false) => S none
  | (none, true) => []
  | (some k, false) => (S (some k)).map low
  | (some k, true) => (S (some k)).map high

@[simp] theorem pack_io (S : ∀ k, List (Γio k)) : pack S (none,false) = S none := rfl
@[simp] theorem pack_low (S : ∀ k, List (Γio k)) (k : Stk) : pack S (some k,false) = (S (some k)).map low := rfl
@[simp] theorem pack_high (S : ∀ k, List (Γio k)) (k : Stk) : pack S (some k,true) = (S (some k)).map high := rfl

theorem pack_update_io (S : ∀ k, List (Γio k)) (w : List Bool) :
    Function.update (pack S) (none,false) w = pack (Function.update S none w) := by
  funext p
  rcases p with ⟨_ | k, _ | _⟩ <;> simp [pack, Function.update]

theorem pack_update_work (S : ∀ k, List (Γio k)) (k : Stk) (w : List Sym) :
    Function.update (Function.update (pack S) (some k,false) (w.map low)) (some k,true) (w.map high) =
      pack (Function.update S (some k) w) := by
  funext p
  rcases p with ⟨_ | j, b⟩
  · cases b <;> simp [pack, Function.update]
  · by_cases h : j = k
    · subst j; cases b <;> simp [pack, Function.update]
    · cases b <;> simp [pack, Function.update, h]

def lower {Λ σ : Type} : TM2.Stmt Γio Λ σ → TM2.Stmt Bits Λ (Local σ)
  | .push none f q => .push (none,false) (fun s => f s.1) (lower q)
  | .push (some k) f q =>
      .push (some k,false) (fun s => low (f s.1)) <|
      .push (some k,true) (fun s => high (f s.1)) (lower q)
  | .peek none f q => .peek (none,false) (fun s b => (f s.1 b,none)) (lower q)
  | .peek (some k) f q =>
      .peek (some k,false) (fun s b => (s.1,b)) <|
      .peek (some k,true) (fun s b => (f s.1 (decode s.2 b),none)) (lower q)
  | .pop none f q => .pop (none,false) (fun s b => (f s.1 b,none)) (lower q)
  | .pop (some k) f q =>
      .pop (some k,false) (fun s b => (s.1,b)) <|
      .pop (some k,true) (fun s b => (f s.1 (decode s.2 b),none)) (lower q)
  | .load f q => .load (fun s => (f s.1,none)) (lower q)
  | .branch p q r => .branch (fun s => p s.1) (lower q) (lower r)
  | .goto f => .goto (fun s => f s.1)
  | .halt => .halt

def packCfg {Λ σ : Type} (c : TM2.Cfg Γio Λ σ) : TM2.Cfg Bits Λ (Local σ) :=
  ⟨c.l,(c.var,none),pack c.stk⟩

theorem stepAux_lower {Λ σ : Type} (q : TM2.Stmt Γio Λ σ) (v : σ) (S : ∀ k, List (Γio k)) :
    TM2.stepAux (lower q) (v,none) (pack S) = packCfg (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    cases k with
    | none => simp only [lower, TM2.stepAux, pack_io, pack_update_io]; exact ih _ _
    | some k =>
      simp only [lower, TM2.stepAux, pack_low]
      rw [Function.update_of_ne (by simp : (some k,true) ≠ (some k,false)), pack_high]
      have he := pack_update_work S k (f v :: S (some k))
      simp only [List.map_cons] at he
      rw [he]
      exact ih _ _
  | peek k f q ih =>
    cases k with
    | none => exact ih _ _
    | some k => simp only [lower, TM2.stepAux, pack_low, pack_high, decode_heads]; exact ih _ _
  | pop k f q ih =>
    cases k with
    | none => simp only [lower, TM2.stepAux, pack_io, pack_update_io]; exact ih _ _
    | some k =>
      simp only [lower, TM2.stepAux, pack_low]
      rw [Function.update_of_ne (by simp : (some k,true) ≠ (some k,false)), pack_high, decode_heads]
      have ht (f : Sym → Bool) : ((S (some k)).map f).tail = ((S (some k)).tail).map f := by cases S (some k) <;> rfl
      rw [ht, ht]
      rw [pack_update_work]
      exact ih _ _
  | load f q ih => exact ih _ _
  | branch p q r ihq ihr => simp only [lower, TM2.stepAux, ihq, ihr]; cases p v <;> rfl
  | goto f => rfl
  | halt => rfl

theorem run_lower {Λ σ : Type} {M : Λ → TM2.Stmt Γio Λ σ} :
    ∀ {n : Nat} {a b : TM2.Cfg Γio Λ σ}, Run (TM2.step M) a n b →
      Run (TM2.step fun l => lower (M l)) (packCfg a) n (packCfg b)
  | 0, _, _, h => by cases h; rfl
  | n+1, ⟨none,v,S⟩, b, ⟨c,hc,_⟩ => by simp [TM2.step] at hc
  | n+1, ⟨some l,v,S⟩, b, ⟨c,hc,h⟩ => by
    refine ⟨packCfg c, ?_, run_lower h⟩
    simp only [TM2.step, Option.some.injEq] at hc
    simp only [packCfg, TM2.step, stepAux_lower, hc]

#print axioms stepAux_lower
#print axioms run_lower
end Groundwork.TM.BooleanStackLowering
