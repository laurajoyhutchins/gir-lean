import GIR.Complexity.Machine.TermProductRouting
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-! Reusable measured reset of the product workspace after routing.
All 22 product/routing stacks are physically cleared, including any
operand words retained by the arithmetic. The insertion ports are
framed. The accumulator terminator is physically reinitialized.
The proof uses a decreasing stack-volume potential, so clearing cost
is linear in the volume actually present, not multiplied by the
number of clear calls. -/
namespace GIR.Complexity.TermProductReset
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open TermProductRouting (Data Code)

def clear (i : Fin 46) : Code := .call (StackRoutines.clearProgram i 60 61)

def clearMany : List (Fin 46) → Code
  | [] => .base .skip
  | i::is => .seq (clear i) (clearMany is)

theorem clear_eval (i : Fin 46) (d : Data) :
    ∃ e : Data, Eval (clear i) (2*(d.stacks i).length+3) d e ∧
      e.stacks = Function.update d.stacks i [] ∧
      (∀ j : Fin 62, j ≠ 60 → j ≠ 61 → e.regs j = d.regs j) := by
  let e : Data := ⟨readRegs d.regs 60 61 none,StackRoutines.clearStacks i d.stacks⟩
  refine ⟨e,.call _ (ListRegisterProgram.clear_run i 60 61 d.regs d.stacks),rfl,?_⟩
  intro j h60 h61
  simp [e,readRegs,h60,h61]

/-- A charged reset for a fixed list of stack ports. The stronger
potential inequality retains the size of every framed stack on both
sides, so that arbitrary unrelated state cannot inflate the reset
allowance once a bound on the cleared volume is available. -/
theorem clearMany_eval (ports : List (Fin 46)) (d : Data) :
    ∃ t e, Eval (clearMany ports) t d e ∧
      t+2*stackBits e.stacks ≤ 2*stackBits d.stacks+3*ports.length ∧
      (∀ i ∈ ports, e.stacks i = []) ∧
      (∀ i ∉ ports, e.stacks i = d.stacks i) ∧
      (∀ j : Fin 62, j ≠ 60 → j ≠ 61 → e.regs j = d.regs j) := by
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
    · intro j h60 h61
      exact (hregs j h60 h61).trans (hr j h60 h61)

def workspace : List (Fin 46) :=
  List.ofFn (fun i : Fin 22 => ⟨24+i.val,by omega⟩)

theorem mem_workspace (i : Fin 46) : i ∈ workspace ↔ 24 ≤ i.val := by
  fin_cases i <;> decide

def reset : Code := clearMany workspace

theorem reset_eval (d : Data) :
    ∃ t e, Eval reset t d e ∧
      t+2*stackBits e.stacks ≤ 2*stackBits d.stacks+66 ∧
      (∀ i : Fin 46, 24 ≤ i.val → e.stacks i = []) ∧
      (∀ i : Fin 46, i.val < 24 → e.stacks i = d.stacks i) ∧
      (∀ j : Fin 62, j.val < 32 → e.regs j = d.regs j) := by
  obtain ⟨t,e,he,ht,hempty,hframe,hregs⟩ := clearMany_eval workspace d
  refine ⟨t,e,he,?_,?_,?_,?_⟩
  · simpa [workspace] using ht
  · intro i hi
    exact hempty i ((mem_workspace i).mpr hi)
  · intro i hi
    exact hframe i (by intro h; have hh := (mem_workspace i).mp h; omega)
  · intro j hj
    apply hregs
    · intro h; rw [h] at hj; omega
    · intro h; rw [h] at hj; omega

def seedAccumulator : Code := .seq (RecordPrograms.atom (.set 60 false))
  (RecordPrograms.atom (.push 36 60))

theorem seedAccumulator_eval (d : Data) (h36 : d.stacks 36 = []) :
    ∃ e : Data, Eval seedAccumulator 2 d e ∧
      e.stacks = Function.update d.stacks 36 [false] ∧
      (∀ j : Fin 62, j ≠ 60 → e.regs j = d.regs j) := by
  let a := (StructuredProgram.Atom.set (60 : Fin 62) false).eval d
  let e := (StructuredProgram.Atom.push (36 : Fin 46) (60 : Fin 62)).eval a
  have he : Eval seedAccumulator 2 d e :=
    (Eval.base (StructuredProgram.Eval.atom _ d)).seq
      (Eval.base (StructuredProgram.Eval.atom _ a))
  refine ⟨e,he,?_,?_⟩
  · simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,h36]
  · intro j hj
    simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hj]

def command : Code := .seq reset seedAccumulator

/-- Workspace reset and physical empty-record seed, ready for the next
pair. In particular, stack 7, stack 12 and register 24 (the insertion
query ports) are not touched. -/
theorem command_eval (d : Data) :
    ∃ t e, Eval command t d e ∧
      t+2*stackBits e.stacks ≤ 2*stackBits d.stacks+70 ∧
      e.stacks 36 = [false] ∧
      (∀ i : Fin 46, 24 ≤ i.val → i ≠ 36 → e.stacks i = []) ∧
      (∀ i : Fin 46, i.val < 24 → e.stacks i = d.stacks i) ∧
      (∀ j : Fin 62, j.val < 32 → e.regs j = d.regs j) := by
  obtain ⟨t,a,ha,ht,hempty,hframe,hregs⟩ := reset_eval d
  have h36 := hempty 36 (by decide)
  obtain ⟨e,he,hs,hr⟩ := seedAccumulator_eval a h36
  have hsize := stackBits_update a.stacks 36 [false]
  rw [← hs,h36] at hsize
  simp only [List.length_nil,List.length_cons,Nat.zero_add] at hsize
  refine ⟨t+2,e,ha.seq he,by omega,?_,?_,?_,?_⟩
  · simp [hs]
  · intro i hi hne
    rw [hs,Function.update_of_ne hne]
    exact hempty i hi
  · intro i hi
    have hne : i ≠ 36 := by intro h; rw [h] at hi; omega
    rw [hs,Function.update_of_ne hne]
    exact hframe i hi
  · intro j hj
    have hne : j ≠ 60 := by intro h; rw [h] at hj; omega
    exact (hr j hne).trans (hregs j hj)

#print axioms clear_eval
#print axioms clearMany_eval
#print axioms mem_workspace
#print axioms reset_eval
#print axioms seedAccumulator_eval
#print axioms command_eval
end GIR.Complexity.TermProductReset
