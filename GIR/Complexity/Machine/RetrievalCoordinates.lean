import GIR.Complexity.Machine.RetrievalTerm
import GIR.Geography.Prepared

/-! Generate canonical degree-coordinate records from actual mismatch bits.
The input is traversed in reverse order so prepending restores the original
coordinate order. No term or coordinate encoding is an executable atom.
The computation of mismatch bits from address records is a separate boundary. -/
namespace GIR.Complexity.RetrievalCoordinates
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredProgram ProgramEncoding

abbrev Data := State 4 2
abbrev Code := Cmd 4 2

def degree (b : Bool) : Nat := if b then 1 else 0
def words (bs : List Bool) : List (List Bool) := bs.map (fun b => binaryNat (degree b))

def state (r : Fin 4 → Bool) (src acc : List Bool) : Data :=
  ⟨r, ![src,acc]⟩

def ready (r : Fin 4 → Bool) (src acc : List Bool) : Data :=
  state (readRegs r 0 1 src.head?) src acc

def seed : Code := .seq (.atom (.set 2 false)) (.atom (.push 1 2))
def peek : Code := .atom (.peek 0 0 1)
def body : Code :=
  .seq (.atom (.pop 0 0 1))
  (.seq (.atom (.set 2 false))
  (.seq (.atom (.push 1 2))
  (.seq (.atom (.push 1 0))
  (.seq (.atom (.set 2 true))
  (.seq (.atom (.push 1 2))
  (.seq (.atom (.push 1 2)) peek))))))

def loop : Code := .while 1 body
def command : Code := .seq seed (.seq peek loop)

theorem seed_eval (r : Fin 4 → Bool) (src acc : List Bool) :
    ∃ q, Eval seed 2 (state r src acc) (state q src (false::acc)) := by
  let a := (Atom.set (2 : Fin 4) false : Atom 4 2).eval (state r src acc)
  let b := (Atom.push (1 : Fin 2) (2 : Fin 4)).eval a
  have hb : b = state b.regs src (false::acc) := by
    apply congrArg₂ State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  exact ⟨b.regs, hb ▸ (Eval.seq (Eval.atom _ _) (Eval.atom _ a))⟩

theorem peek_eval (r : Fin 4 → Bool) (src acc : List Bool) :
    Eval peek 1 (state r src acc) (ready r src acc) := by
  cases src <;> exact Eval.atom _ _

theorem body_eval (r : Fin 4 → Bool) (b : Bool) (bs : List Bool) (acc : List Bool) :
    ∃ q, Eval body 8 (ready r (b::bs) acc)
      (ready q bs (true::true::b::false::acc)) := by
  let a := (Atom.pop (0 : Fin 2) (0 : Fin 4) 1).eval (ready r (b::bs) acc)
  let c := (Atom.set (2 : Fin 4) false : Atom 4 2).eval a
  let d := (Atom.push (1 : Fin 2) (2 : Fin 4)).eval c
  let e := (Atom.push (1 : Fin 2) (0 : Fin 4)).eval d
  let f := (Atom.set (2 : Fin 4) true : Atom 4 2).eval e
  let g := (Atom.push (1 : Fin 2) (2 : Fin 4)).eval f
  let h := (Atom.push (1 : Fin 2) (2 : Fin 4)).eval g
  have hh : h = state h.regs bs (true::true::b::false::acc) := by
    apply congrArg₂ State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  have hp : Eval peek 1 h (ready h.regs bs (true::true::b::false::acc)) := by
    rw [hh]
    exact peek_eval _ _ _
  exact ⟨h.regs, (Eval.atom _ _).seq ((Eval.atom _ a).seq
    ((Eval.atom _ c).seq ((Eval.atom _ d).seq ((Eval.atom _ e).seq
    ((Eval.atom _ f).seq ((Eval.atom _ g).seq hp))))))⟩

theorem record_cons (b : Bool) (acc : List (List Bool)) :
    encodeRecords (binaryNat (degree b)::acc) =
      true::true::b::false::encodeRecords acc := by
  cases b <;> rfl

theorem loop_eval (r : Fin 4 → Bool) (src : List Bool) (acc : List (List Bool)) :
    ∃ q, Eval loop (9*src.length+1) (ready r src (encodeRecords acc))
      (ready q [] (encodeRecords (words src.reverse ++ acc))) := by
  induction src generalizing r acc with
  | nil =>
    exact ⟨r, by simpa [words,loop] using
      (Eval.while_false (body:=body) (test:=1)
        (a:=ready r [] (encodeRecords acc)) (by rfl))⟩
  | cons b bs ih =>
    obtain ⟨q,hq⟩ := body_eval r b bs (encodeRecords acc)
    rw [← record_cons] at hq
    obtain ⟨f,hf⟩ := ih q (binaryNat (degree b)::acc)
    have hg : (ready r (b::bs) (encodeRecords acc)).regs 1 = true := rfl
    have h := Eval.while_true hg hq hf
    simpa [loop,words,List.reverse_cons,List.map_append,List.append_assoc,
      Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (show ∃ f, Eval loop (8+(9*bs.length+1)+1)
        (ready r (b::bs) (encodeRecords acc))
        (ready f [] (encodeRecords (words bs.reverse ++
          binaryNat (degree b)::acc))) from ⟨f,h⟩)

theorem command_eval (r : Fin 4 → Bool) (bs : List Bool) :
    ∃ q, Eval command (9*bs.length+4) (state r bs.reverse [])
      (ready q [] (encodeRecords (words bs))) := by
  obtain ⟨a,ha⟩ := seed_eval r bs.reverse []
  obtain ⟨q,hq⟩ := loop_eval a bs.reverse []
  have hp := peek_eval a bs.reverse [false]
  have h := ha.seq (hp.seq hq)
  simpa [command,List.reverse_reverse,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    using (show ∃ q, Eval command (2+(1+(9*bs.reverse.length+1)))
      (state r bs.reverse [])
      (ready q [] (encodeRecords (words bs.reverse.reverse ++ []))) from ⟨q,h⟩)

theorem words_degree (bs : List Bool) :
    words bs = (bs.map degree).map binaryNat := by
  simp [words,List.map_map,Function.comp_def]

example : words [true,false,true] = [[true],[false],[true]] := by decide
example : words [] = [] := rfl

#print axioms seed_eval
#print axioms body_eval
#print axioms loop_eval
#print axioms command_eval
end GIR.Complexity.RetrievalCoordinates
