import GIR.Complexity.Representation.FixedCoefficientTape
import OAI.Algorithms.SubexponentialSAT.StructuredProgram

/-! One counted Boolean-stack prefix transfer, reusable for seeking to
an indexed cell and extracting its fixed width. The count is supplied as
a unary word; constructing the count, restoring the prefix, signed
arithmetic and width padding are distinct caller obligations. -/
namespace GIR.Complexity.FixedCoefficientCursor
open OAI.Algorithms.SubexponentialSAT
open StructuredProgram BitProgram
open FixedCoefficientTape

abbrev Data := State 2 3
abbrev Code := Cmd 2 3

/-- Stack 0 is the source, stack 1 the unary remaining count, and stack
2 the reversed buffer. Reg 1 is the presence flag of the count. -/
def data (regs : Fin 2 → Bool) (xs : List Bool) (n : Nat) (acc : List Bool) : Data :=
  ⟨regs, fun i => if i = 0 then xs
    else if i = 1 then List.replicate n true else acc⟩

def ready (xs : List Bool) (n : Nat) (acc : List Bool) : Data :=
  data (fun _ => decide (0 < n)) xs n acc

def init : Code := .atom (.peek 1 0 1)

def body : Code :=
  .seq (.atom (.pop 1 0 1))
    (.seq (.atom (.pop 0 0 1))
      (.seq (.atom (.push 2 0)) init))

def command : Code := .seq init (.while 1 body)

private theorem init_eval (regs : Fin 2 → Bool) (xs : List Bool) (n : Nat)
    (acc : List Bool) : Eval init 1 (data regs xs n acc) (ready xs n acc) := by
  let e := (Atom.peek 1 0 1 : Atom 2 3).eval (data regs xs n acc)
  have he : Eval init 1 (data regs xs n acc) e := .atom _ _
  have h : e = ready xs n acc := by
    apply congrArg₂ State.mk
    · funext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> cases n <;>
        simp [e, Atom.eval, Atom.instr, State.ofCfg, execInstr, readRegs,
          data, ready, Function.update, List.replicate_succ]
    · rfl
  rwa [h] at he

private theorem body_eval (b : Bool) (xs : List Bool) (n : Nat)
    (acc : List Bool) : Eval body 4 (ready (b::xs) (n+1) acc) (ready xs n (b::acc)) := by
  let a := (Atom.pop 1 0 1 : Atom 2 3).eval (ready (b::xs) (n+1) acc)
  let c := (Atom.pop 0 0 1 : Atom 2 3).eval a
  let d := (Atom.push 2 0 : Atom 2 3).eval c
  let e := (Atom.peek 1 0 1 : Atom 2 3).eval d
  have he : Eval body 4 (ready (b::xs) (n+1) acc) e :=
    .seq (.atom _ _) (.seq (.atom _ _) (.seq (.atom _ _) (.atom _ _)))
  have h : e = ready xs n (b::acc) := by
    apply congrArg₂ State.mk
    · funext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> cases n <;>
        simp [e,d,c,a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,
          data,ready,Function.update,List.replicate_succ]
    · funext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl <;>
        simp [e,d,c,a,Atom.eval,Atom.instr,State.ofCfg,execInstr,readRegs,
          data,ready,Function.update,List.replicate_succ]
  rwa [h] at he

/-- The guard and four atoms are charged for every visited bit; there is
one final failed guard. The untouched suffix is never traversed. -/
theorem loop_eval (pre tail acc : List Bool) :
    Eval (.while 1 body) (5*pre.length+1) (ready (pre++tail) pre.length acc)
      (ready tail 0 (pre.reverse++acc)) := by
  induction pre generalizing acc with
  | nil => exact .while_false (by simp [ready,data])
  | cons b pre ih =>
    have ht : (ready ((b::pre)++tail) (b::pre).length acc).regs 1 = true := by
      simp [ready,data]
    have he := Eval.while_true ht (body_eval b (pre++tail) pre.length acc) (ih (b::acc))
    simp only [List.length_cons, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    rw [show 5*(pre.length+1)+1 = 4+(5*pre.length+1)+1 by omega]
    exact he

theorem command_eval (regs : Fin 2 → Bool) (pre tail acc : List Bool) :
    Eval command (5*pre.length+2) (data regs (pre++tail) pre.length acc)
      (ready tail 0 (pre.reverse++acc)) := by
  rw [show 5*pre.length+2 = 1+(5*pre.length+1) by omega]
  exact .seq (init_eval regs (pre++tail) pre.length acc) (loop_eval pre tail acc)

/-- Seek to an actual coefficient boundary, with the exact preloaded
unary bit offset, not a key lookup or a unit-cost index operation. -/
theorem seekCell_eval (regs : Fin 2 → Bool) (w : Nat) (pre post : List Int) (z : Int) :
    Eval command (5*(pre.length*(w+1))+2)
      (data regs (encodeTable w (pre++z::post)) (pre.length*(w+1)) [])
      (ready (encodeCell w z ++ encodeTable w post) 0 (encodeTable w pre).reverse) := by
  simpa [encodeTable,List.flatMap_append,List.append_assoc] using
    command_eval regs (encodeTable w pre) (encodeCell w z ++ encodeTable w post) []

def program := StructuredProgram.compiled command 0 2

/-- The existing compiler supplies the fixed program-specific primitive
overhead. This theorem is only about the preloaded cursor primitive. -/
theorem command_primitive (regs : Fin 2 → Bool) (pre tail acc : List Bool) :
    Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program * ((5*pre.length+2)+1))
      (BitProgram.primitiveCfg program
        ((data regs (pre++tail) pre.length acc).withPC (some program.entry)))
      (BitProgram.primitiveCfg program
        ((ready tail 0 (pre.reverse++acc)).withPC none)) :=
  StructuredProgram.primitive_execution (command_eval regs pre tail acc) 0 2

#print axioms loop_eval
#print axioms command_eval
#print axioms seekCell_eval
#print axioms command_primitive
end GIR.Complexity.FixedCoefficientCursor
