import GIR.Complexity.Machine.ProducerControl
import GIR.RobustRetrieval.RobustRetrieval

/-! A physical single-pass selector for one slot occurrence. Copied key
and slot masks are consumed in parallel with a copied unary axis cursor.
There is no subset, indexing, or disjointness oracle. The two result
registers determine whether to emit the variable ID and on which side. -/
namespace GIR.Complexity.ProducerSelectorMask
open OAI.Algorithms.SubexponentialSAT BitProgram StructuredProgram
open GIR.RobustRetrieval
open ProducerControl (radixWord)

abbrev Data := State 9 3
abbrev Code := Cmd 9 3

def state (r : Fin 9 → Bool) (key slot axis : List Bool) : Data := ⟨r, fun i => if i = 0 then key else if i = 1 then slot else axis⟩
def ready (r : Fin 9 → Bool) (key slot axis : List Bool) : Data :=
  state (readRegs r 0 1 key.head?) key slot axis

def peek : Code := .atom (.peek 0 0 1)
def init : Code := .seq (.atom (.set 4 true)) (.atom (.set 5 false))
def body : Code :=
  .seq (.atom (.pop 0 0 1))
  (.seq (.atom (.pop 1 2 3))
  (.seq (.atom (.pop 2 6 7))
  (.seq (.atom (.band 8 0 2))
  (.seq (.atom (.bnot 8 8))
  (.seq (.atom (.band 4 4 8))
  (.seq (.atom (.bnot 8 6))
  (.seq (.atom (.band 8 8 7))
  (.seq (.atom (.band 8 8 2))
  (.seq (.atom (.bor 5 5 8)) peek)))))))))
def loop : Code := .while 1 body
def command : Code := .seq init (.seq peek loop)

def side : List Bool → List Bool → Bool
  | [], _ => false
  | b::bs, ax => ((ax.head? == some false) && b) || side bs ax.tail

theorem side_radix (slot : List Bool) (axis : Nat) : side slot (radixWord axis) = slot[axis]! := by
  induction slot generalizing axis with
  | nil => cases axis <;> simp [side]
  | cons b bs ih =>
    cases axis with
    | zero =>
      have hz (xs : List Bool) : side xs [] = false := by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [side,ih]
      simp [side,radixWord,hz]
    | succ n =>
      simpa [side,radixWord,List.replicate_succ] using ih n

theorem peek_eval (r : Fin 9 → Bool) (u s ax : List Bool) :
    Eval peek 1 (state r u s ax) (ready r u s ax) := by
  cases u <;> exact .atom _ _

set_option maxHeartbeats 2000000 in
theorem body_eval (r : Fin 9 → Bool) (a b : Bool) (u s ax : List Bool) :
    ∃ q, Eval body 11 (ready r (a::u) (b::s) ax) (ready q u s ax.tail) ∧
      q 4 = (r 4 && !(a && b)) ∧
      q 5 = (r 5 || ((ax.head? == some false) && b)) := by
  let x := (Atom.pop (0 : Fin 3) (0 : Fin 9) 1).eval (ready r (a::u) (b::s) ax)
  let y := (Atom.pop (1 : Fin 3) (2 : Fin 9) 3).eval x
  let z := (Atom.pop (2 : Fin 3) (6 : Fin 9) 7).eval y
  let c := (Atom.band (s:=3) (8 : Fin 9) 0 2).eval z
  let d := (Atom.bnot (s:=3) (8 : Fin 9) 8).eval c
  let e := (Atom.band (s:=3) (4 : Fin 9) 4 8).eval d
  let f := (Atom.bnot (s:=3) (8 : Fin 9) 6).eval e
  let g := (Atom.band (s:=3) (8 : Fin 9) 8 7).eval f
  let h := (Atom.band (s:=3) (8 : Fin 9) 8 2).eval g
  let m := (Atom.bor (s:=3) (5 : Fin 9) 5 8).eval h
  have hm : m = state m.regs u s ax.tail := by
    apply congrArg₂ State.mk
    · rfl
    · funext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl|rfl|rfl <;> rfl
  have hp : Eval peek 1 m (ready m.regs u s ax.tail) := by
    rw [hm]
    exact peek_eval _ _ _ _
  refine ⟨m.regs,(Eval.atom _ _).seq ((Eval.atom _ x).seq
    ((Eval.atom _ y).seq ((Eval.atom _ z).seq ((Eval.atom _ c).seq
      ((Eval.atom _ d).seq ((Eval.atom _ e).seq ((Eval.atom _ f).seq
        ((Eval.atom _ g).seq ((Eval.atom _ h).seq hp))))))))),?_,?_⟩
  · simp [m,h,g,f,e,d,c,z,y,x,ready,state,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,
      Function.update_same,Function.update_noteq]
  · cases ax with
    | nil =>
      simp [m,h,g,f,e,d,c,z,y,x,ready,state,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,
        Function.update_same,Function.update_noteq]
    | cons t ts =>
      cases t <;> simp [m,h,g,f,e,d,c,z,y,x,ready,state,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,
        Function.update_same,Function.update_noteq]

theorem loop_eval (r : Fin 9 → Bool) (u s ax : List Bool) (hl : u.length = s.length) :
    ∃ q, Eval loop (12*u.length+1) (ready r u s ax) (ready q [] [] (ax.drop u.length)) ∧
      q 4 = (r 4 && disjoint u s) ∧ q 5 = (r 5 || side s ax) := by
  induction u generalizing r s ax with
  | nil =>
    cases s with
    | nil => exact ⟨r,.while_false (by rfl),by simp [disjoint],by simp [side]⟩
    | cons b s => simp at hl
  | cons a u ih =>
    cases s with
    | nil => simp at hl
    | cons b s =>
      obtain ⟨q,hq,hdis,hside⟩ := body_eval r a b u s ax
      obtain ⟨p,hp,hd,hs⟩ := ih q s ax.tail (by simpa using hl)
      have hg : (ready r (a::u) (b::s) ax).regs 1 = true := rfl
      refine ⟨p,?_,?_,?_⟩
      · rw [List.length_cons,show 12*(u.length+1)+1 = 11+(12*u.length+1)+1 by omega]
        have ht : ax.tail.drop u.length = ax.drop (u.length+1) := by
          cases ax with
          | nil => simp
          | cons a ax => rfl
        rw [← ht]
        exact .while_true hg hq hp
      · rw [hd,hdis]; simp [disjoint,Bool.and_assoc]
      · rw [hs,hside]; simp [side,Bool.or_assoc]

theorem command_eval (r : Fin 9 → Bool) (key slot : List Bool) (axis : Nat)
    (hlen : key.length = slot.length) (ha : axis < key.length) :
    ∃ q, Eval command (12*key.length+4)
      (state r key slot (radixWord axis)) (ready q [] [] []) ∧
      q 4 = disjoint key slot ∧ q 5 = slot[axis]! := by
  let a := (Atom.set (s:=3) (4 : Fin 9) true).eval (state r key slot (radixWord axis))
  let b := (Atom.set (s:=3) (5 : Fin 9) false).eval a
  have hb : b = state b.regs key slot (radixWord axis) := rfl
  have hi : Eval init 2 (state r key slot (radixWord axis)) (state b.regs key slot (radixWord axis)) := by
    rw [← hb]; exact (Eval.atom _ _).seq (Eval.atom _ a)
  obtain ⟨q,hq,hd,hs⟩ := loop_eval b.regs key slot (radixWord axis) hlen
  have h4 : b.regs 4 = true := rfl
  have h5 : b.regs 5 = false := rfl
  have hax : (radixWord axis).drop key.length = [] := by
    apply List.drop_eq_nil_iff.mpr
    simp [radixWord]; omega
  rw [hax] at hq
  refine ⟨q,?_,?_,?_⟩
  · rw [show 12*key.length+4 = 2+(1+(12*key.length+1)) by omega]
    exact hi.seq ((peek_eval _ _ _ _).seq hq)
  · simpa [h4] using hd
  · simpa [h5,side_radix] using hs

#print axioms command_eval
end GIR.Complexity.ProducerSelectorMask
