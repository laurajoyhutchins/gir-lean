import OAI.Algorithms.SubexponentialSAT.StructuredProgram
import GIR.Complexity.Machine.AdviceConstant

/-! One actual bit scan of an advice key and query mask. Register 4
accumulates subset admission and register 5 accumulates odd parity.
The key comes from the already bounded public advice enumeration.
No weight or subset oracle is an executable instruction. -/
namespace GIR.Complexity.AdviceMaskGuard
open GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredProgram

abbrev Data := State 7 2
abbrev Code := Cmd 7 2

def state (r : Fin 7 → Bool) (u s : Mask) : Data := ⟨r, ![u,s]⟩
def ready (r : Fin 7 → Bool) (u s : Mask) : Data :=
  state (readRegs r 0 1 u.head?) u s

def peek : Code := .atom (.peek 0 0 1)
def init : Code := .seq (.atom (.set 4 true)) (.atom (.set 5 false))
def body : Code :=
  .seq (.atom (.pop 0 0 1))
  (.seq (.atom (.pop 1 2 3))
  (.seq (.atom (.bnot 6 0))
  (.seq (.atom (.bor 6 6 2))
  (.seq (.atom (.band 4 4 6))
  (.seq (.atom (.bxor 5 5 0)) peek)))))
def loop : Code := .while 1 body
def command : Code := .seq init (.seq peek loop)

theorem peek_eval (r : Fin 7 → Bool) (u s : Mask) :
    Eval peek 1 (state r u s) (ready r u s) := by
  cases u <;> exact Eval.atom _ _

theorem body_eval (r : Fin 7 → Bool) (a b : Bool) (u s : Mask) :
    ∃ q, Eval body 7 (ready r (a::u) (b::s)) (ready q u s) ∧
      q 4 = (r 4 && (!a || b)) ∧ q 5 = Bool.xor (r 5) a := by
  let x := (Atom.pop (0 : Fin 2) (0 : Fin 7) 1).eval (ready r (a::u) (b::s))
  let y := (Atom.pop (1 : Fin 2) (2 : Fin 7) 3).eval x
  let z := (Atom.bnot (6 : Fin 7) 0 : Atom 7 2).eval y
  let p := (Atom.bor (6 : Fin 7) 6 2 : Atom 7 2).eval z
  let c := (Atom.band (4 : Fin 7) 4 6 : Atom 7 2).eval p
  let d := (Atom.bxor (5 : Fin 7) 5 0 : Atom 7 2).eval c
  have hd : d = state d.regs u s := by
    apply congrArg₂ State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  have hpeek : Eval peek 1 d (ready d.regs u s) := by
    rw [hd]; exact peek_eval _ _ _
  refine ⟨d.regs,(Eval.atom _ _).seq ((Eval.atom _ x).seq
    ((Eval.atom _ y).seq ((Eval.atom _ z).seq ((Eval.atom _ p).seq
      ((Eval.atom _ c).seq hpeek))))),?_,?_⟩
  · cases a <;> cases b <;> cases h : r 4 <;> simp [d,c,p,z,y,x,ready,state,
      Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,h]
  · cases a <;> cases h : r 5 <;> simp [d,c,p,z,y,x,ready,state,
      Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,h,Bool.xor]

def odd (u : Mask) : Bool := decide (weight u % 2 ≠ 0)

theorem odd_cons (a : Bool) (u : Mask) : odd (a::u) = Bool.xor a (odd u) := by
  cases a
  · simp [odd,weight,Bool.xor]
  · by_cases h : weight u % 2 = 0
    · have hh : (1+weight u)%2 ≠ 0 := by omega
      simp [odd,weight,h,hh,Bool.xor]
    · have hh : (1+weight u)%2 = 0 := by omega
      simp [odd,weight,h,hh,Bool.xor]

theorem loop_eval (r : Fin 7 → Bool) (u s : Mask) (hl : u.length = s.length) :
    ∃ q, Eval loop (8*u.length+1) (ready r u s) (ready q [] []) ∧
      q 4 = (r 4 && subset u s) ∧ q 5 = Bool.xor (r 5) (odd u) := by
  induction u generalizing r s with
  | nil =>
    cases s with
    | nil =>
      refine ⟨r,Eval.while_false (by rfl),?_,?_⟩ <;>
        simp [subset,odd,weight,Bool.xor]
    | cons b s => simp at hl
  | cons a u ih =>
    cases s with
    | nil => simp at hl
    | cons b s =>
      obtain ⟨q,hq,hsub,hodd⟩ := body_eval r a b u s
      obtain ⟨p,hp,hps,hpo⟩ := ih q s (by simpa using hl)
      have hg : (ready r (a::u) (b::s)).regs 1 = true := rfl
      refine ⟨p,?_,?_,?_⟩
      · rw [List.length_cons,show 8*(u.length+1)+1 = 7+(8*u.length+1)+1 by omega]
        exact Eval.while_true hg hq hp
      · rw [hps,hsub]
        simp [subset,Bool.and_assoc]
      · rw [hpo,hodd,odd_cons]
        cases r 5 <;> cases a <;> cases odd u <;> rfl

theorem command_eval (r : Fin 7 → Bool) (u s : Mask) (hl : u.length = s.length) :
    ∃ q, Eval command (8*u.length+4) (state r u s) (ready q [] []) ∧
      q 4 = subset u s ∧ q 5 = odd u := by
  let a := (Atom.set (4 : Fin 7) true : Atom 7 2).eval (state r u s)
  let b := (Atom.set (5 : Fin 7) false : Atom 7 2).eval a
  have hb : b = state b.regs u s := by
    apply congrArg₂ State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  have hinit : Eval init 2 (state r u s) (state b.regs u s) := by
    rw [← hb]
    exact (Eval.atom _ _).seq (Eval.atom _ a)
  obtain ⟨q,hq,hs,ho⟩ := loop_eval b.regs u s hl
  have h4 : b.regs 4 = true := rfl
  have h5 : b.regs 5 = false := rfl
  refine ⟨q,?_,?_,?_⟩
  · rw [show 8*u.length+4 = 2+(1+(8*u.length+1)) by omega]
    exact hinit.seq ((peek_eval _ _ _).seq hq)
  · simpa [h4] using hs
  · simpa [h5,Bool.xor] using ho

theorem signed_value (u s : Mask) (z : Int) :
    (if subset u s then (if odd u then -z else z) else 0) =
      AdviceConstant.contribution s u z := by
  by_cases h : weight u % 2 = 0 <;> simp [AdviceConstant.contribution,
    AdviceConstant.paritySign,odd,h]

#print axioms body_eval
#print axioms loop_eval
#print axioms command_eval
#print axioms signed_value
end GIR.Complexity.AdviceMaskGuard
