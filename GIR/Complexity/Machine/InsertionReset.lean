import GIR.Complexity.Machine.InsertionFinish
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-! Actual reset of all insertion scratch ports, leaving the updated
polynomial on port zero. Reuse the telescoping clear proof from the
product workspace with the insertion dimensions and scratch registers.
Seed the empty inspected prefix for the next invocation. -/
namespace GIR.Complexity.InsertionReset
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open InsertionCoefficientRouting (Data Code)

def clear (i : Fin 24) : Code := .call (StackRoutines.clearProgram i 29 30)

def clearMany : List (Fin 24) → Code
  | [] => .base .skip
  | i::is => .seq (clear i) (clearMany is)

theorem clear_eval (i : Fin 24) (d : Data) :
    ∃ e : Data, Eval (clear i) (2*(d.stacks i).length+3) d e ∧
      e.stacks = Function.update d.stacks i [] ∧
      (∀ j : Fin 32, j ≠ 29 → j ≠ 30 → e.regs j = d.regs j) := by
  let e : Data := ⟨readRegs d.regs 29 30 none,StackRoutines.clearStacks i d.stacks⟩
  refine ⟨e,.call _ (ListRegisterProgram.clear_run i 29 30 d.regs d.stacks),rfl,?_⟩
  intro j h29 h30
  simp [e,readRegs,h29,h30]

/-- A charged reset for a fixed list of stack ports. The stronger
potential inequality retains the size of every framed stack on both
sides, so that arbitrary unrelated state cannot inflate the reset
allowance once a bound on the cleared volume is available. -/
theorem clearMany_eval (ports : List (Fin 24)) (d : Data) :
    ∃ t e, Eval (clearMany ports) t d e ∧
      t+2*stackBits e.stacks ≤ 2*stackBits d.stacks+3*ports.length ∧
      (∀ i ∈ ports, e.stacks i = []) ∧
      (∀ i ∉ ports, e.stacks i = d.stacks i) ∧
      (∀ j : Fin 32, j ≠ 29 → j ≠ 30 → e.regs j = d.regs j) := by
  induction ports generalizing d with
  | nil =>
    exact ⟨0,d,.base (.skip d),by simp,by simp,by simp,by simp⟩
  | cons i is ih =>
    obtain ⟨a,ha,hs,hr⟩ := clear_eval i d
    obtain ⟨t,e,he,ht,hempty,hframe,hregs⟩ := ih a
    have hsize := stackBits_update d.stacks i []
    rw [← hs] at hsize
    simp only [List.length_nil] at hsize
    refine ⟨_,e,ha.seq he,?_,?_,?_,?_⟩
    · simp only [List.length_cons]
      omega
    · intro j hj
      by_cases h : j ∈ is
      · exact hempty j h
      · have hji : j = i := by simpa [h] using hj
        subst j
        rw [hframe i h,hs,Function.update_self]
    · intro j hj
      have hji : j ≠ i := by intro h; subst j; exact hj (by simp)
      have hjis : j ∉ is := by intro h; exact hj (by simp [h])
      rw [hframe j hjis,hs,Function.update_of_ne hji]
    · intro j h29 h30
      exact (hregs j h29 h30).trans (hr j h29 h30)


def workspace : List (Fin 24) :=
  List.ofFn (fun i : Fin 23 => ⟨1+i.val,by omega⟩)

theorem mem_workspace (i : Fin 24) : i ∈ workspace ↔ i ≠ 0 := by
  fin_cases i <;> decide

def reset : Code := clearMany workspace

def seedAccumulator : Code := .seq (RecordPrograms.atom (.set 29 false))
  (RecordPrograms.atom (.push 10 29))

theorem seedAccumulator_eval (d : Data) (h10 : d.stacks 10 = []) :
    ∃ e : Data, Eval seedAccumulator 2 d e ∧
      e.stacks = Function.update d.stacks 10 [false] ∧
      (∀ j : Fin 32, j ≠ 29 → e.regs j = d.regs j) := by
  let a := (StructuredProgram.Atom.set (29 : Fin 32) false).eval d
  let e := (StructuredProgram.Atom.push (10 : Fin 24) (29 : Fin 32)).eval a
  have he : Eval seedAccumulator 2 d e :=
    (Eval.base (StructuredProgram.Eval.atom _ d)).seq
      (Eval.base (StructuredProgram.Eval.atom _ a))
  refine ⟨e,he,?_,?_⟩
  · simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,h10]
  · intro j hj
    simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hj]


def command : Code := .seq reset seedAccumulator

theorem command_eval (d : Data) :
    ∃ t e, Eval command t d e ∧
      t+2*stackBits e.stacks ≤ 2*stackBits d.stacks+73 ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 10 = [false] ∧
      (∀ i : Fin 24, i ≠ 0 → i ≠ 10 → e.stacks i = []) := by
  obtain ⟨t,a,ha,ht,hempty,hframe,_⟩ := clearMany_eval workspace d
  have ht' : t+2*stackBits a.stacks ≤ 2*stackBits d.stacks+69 := by
    simpa [workspace] using ht
  have h10 := hempty 10 ((mem_workspace 10).mpr (by decide))
  obtain ⟨e,he,hs,_⟩ := seedAccumulator_eval a h10
  have hsize := stackBits_update a.stacks 10 [false]
  rw [← hs,h10] at hsize
  simp only [List.length_nil,List.length_cons,Nat.zero_add] at hsize
  refine ⟨t+2,e,ha.seq he,by omega,?_,?_,?_⟩
  · rw [hs,Function.update_of_ne (by decide : (0 : Fin 24) ≠ 10)]
    exact hframe 0 (by simp [mem_workspace])
  · simp [hs]
  · intro i h0 hne
    rw [hs,Function.update_of_ne hne]
    exact hempty i ((mem_workspace i).mpr h0)

#print axioms clearMany_eval
#print axioms command_eval
end GIR.Complexity.InsertionReset
