import GIR.Complexity.Machine.AddressMismatch

/-! Selection from a genuine forward mismatch cursor and a unary axis
word. The loop consumes exactly axis cells before reading the selected
coordinate. Remote/local and assignment are actual registers. The
reverse cursor used by the producer must be separately preserved; the
caller can use the measured archive-copy and transfer operations. -/
namespace GIR.Complexity.RetrievalSelection
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredProgram

abbrev Data := State 6 2
abbrev Code := Cmd 6 2

def state (r : Fin 6 → Bool) (axis cursor : List Bool) : Data :=
  ⟨r, ![axis,cursor]⟩
def ready (r : Fin 6 → Bool) (axis cursor : List Bool) : Data :=
  state (readRegs r 0 1 axis.head?) axis cursor

def peek : Code := .atom (.peek 0 0 1)
def body : Code := .seq (.atom (.pop 0 0 1))
  (.seq (.atom (.pop 1 2 3)) peek)
def loop : Code := .while 1 body
def select : Code := .seq (.atom (.pop 1 2 3))
  (.seq (.atom (.bxor 2 2 4))
  (.seq (.atom (.bnot 2 2)) (.atom (.band 2 2 5))))
def command : Code := .seq peek (.seq loop select)

theorem peek_eval (r : Fin 6 → Bool) (axis cursor : List Bool) :
    Eval peek 1 (state r axis cursor) (ready r axis cursor) := by
  cases axis <;> exact Eval.atom _ _

theorem body_eval (r : Fin 6 → Bool) (n : Nat) (b : Bool) (bs : List Bool) :
    ∃ q, Eval body 3 (ready r (List.replicate (n+1) true) (b::bs))
      (ready q (List.replicate n true) bs) ∧
      q 4 = r 4 ∧ q 5 = r 5 := by
  let a := (Atom.pop (0 : Fin 2) (0 : Fin 6) 1).eval
    (ready r (List.replicate (n+1) true) (b::bs))
  let c := (Atom.pop (1 : Fin 2) (2 : Fin 6) 3).eval a
  have hc : c = state c.regs (List.replicate n true) bs := by
    apply congrArg₂ State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  have hp : Eval peek 1 c (ready c.regs (List.replicate n true) bs) := by
    rw [hc]; exact peek_eval _ _ _
  refine ⟨c.regs,(Eval.atom _ _).seq ((Eval.atom _ a).seq hp),?_,?_⟩ <;> rfl

theorem loop_eval (r : Fin 6 → Bool) (n : Nat) (bs : List Bool)
    (hn : n ≤ bs.length) :
    ∃ q, Eval loop (4*n+1) (ready r (List.replicate n true) bs)
      (ready q [] (bs.drop n)) ∧ q 4 = r 4 ∧ q 5 = r 5 := by
  induction n generalizing r bs with
  | zero =>
    refine ⟨r,?_,rfl,rfl⟩
    exact Eval.while_false (by rfl)
  | succ n ih =>
    cases bs with
    | nil => simp at hn
    | cons b bs =>
      obtain ⟨q,hq,h4,h5⟩ := body_eval r n b bs
      obtain ⟨p,hp,hp4,hp5⟩ := ih q bs (by simpa using hn)
      have hguard : (ready r (List.replicate (n+1) true) (b::bs)).regs 1 = true := rfl
      have h := Eval.while_true hguard hq hp
      refine ⟨p,?_,hp4.trans h4,hp5.trans h5⟩
      rw [show 4*(n+1)+1 = 3+(4*n+1)+1 by omega]
      exact h

theorem select_eval (r : Fin 6 → Bool) (b : Bool) (bs : List Bool) :
    ∃ e, Eval select 4 (ready r [] (b::bs)) e ∧
      e.regs 2 = (decide (b = r 4) && r 5) ∧
      e.stacks 0 = [] ∧ e.stacks 1 = bs ∧ e.regs 4 = r 4 ∧ e.regs 5 = r 5 := by
  let a := (Atom.pop (1 : Fin 2) (2 : Fin 6) 3).eval (ready r [] (b::bs))
  let c := (Atom.bxor (2 : Fin 6) 2 4 : Atom 6 2).eval a
  let d := (Atom.bnot (2 : Fin 6) 2 : Atom 6 2).eval c
  let e := (Atom.band (2 : Fin 6) 2 5 : Atom 6 2).eval d
  refine ⟨e,(Eval.atom _ _).seq ((Eval.atom _ a).seq
    ((Eval.atom _ c).seq (Eval.atom _ d))),?_,rfl,rfl,rfl,rfl⟩
  cases b <;> cases h : r 4 <;> cases h' : r 5 <;>
    simp [e,d,c,a,ready,state,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,h,h']

/-- Exactly the runtime local/remote assignment selection predicate.
A valid coordinate index is an explicit admission premise. -/
theorem command_eval (r : Fin 6 → Bool) (axis : Nat) (bs : List Bool)
    (ha : axis < bs.length) :
    ∃ e, Eval command (4*axis+6)
      (state r (List.replicate axis true) bs) e ∧
      e.regs 2 = (decide (bs[axis]! = r 4) && r 5) ∧
      e.stacks 0 = [] ∧ e.stacks 1 = bs.drop (axis+1) ∧
      e.regs 4 = r 4 ∧ e.regs 5 = r 5 := by
  obtain ⟨q,hq,h4,h5⟩ := loop_eval r axis bs (by omega)
  have hb : bs.drop axis = bs[axis]! :: bs.drop (axis+1) := by
    rw [getElem!_pos bs axis ha]
    exact List.drop_eq_getElem_cons ha
  rw [hb] at hq
  obtain ⟨e,he,hs,h0,h1,hr4,hr5⟩ := select_eval q (bs[axis]!) (bs.drop (axis+1))
  have h := (peek_eval r (List.replicate axis true) bs).seq (hq.seq he)
  refine ⟨e,?_,?_,h0,h1,hr4.trans h4,hr5.trans h5⟩
  · rw [show 4*axis+6 = 1+((4*axis+1)+4) by omega]
    exact h
  · simpa [h4,h5] using hs

#print axioms body_eval
#print axioms loop_eval
#print axioms select_eval
#print axioms command_eval
end GIR.Complexity.RetrievalSelection
