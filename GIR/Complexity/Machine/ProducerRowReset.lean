import GIR.Complexity.Machine.MeasuredPolynomialProduct
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! Reset the actual 68-register / 52-stack arithmetic row before
initializing a new product or signed cluster sum. Only fixed stack
indices appear in the command syntax. Old words are cleared by measured
finite loops, never by a host-side replacement of the state. -/
namespace GIR.Complexity.ProducerRowReset
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open PairReplay (Data Code)

def clearOne (p : Fin 52) : Code :=
  .call (StackRoutines.clearProgram p 62 63)

def clearedOne (p : Fin 52) (d : Data) : Data :=
  ⟨readRegs d.regs 62 63 none, StackRoutines.clearStacks p d.stacks⟩

theorem clearOne_eval (p : Fin 52) (d : Data) :
    Eval (clearOne p) (2*(d.stacks p).length+3) d (clearedOne p d) :=
  .call _ (ListRegisterProgram.clear_run p 62 63 d.regs d.stacks)

def clearMany : List (Fin 52) → Code
  | [] => .base .skip
  | p::ps => .seq (clearOne p) (clearMany ps)

def clearedMany : List (Fin 52) → Data → Data
  | [], d => d
  | p::ps, d => clearedMany ps (clearedOne p d)

def clearCost : List (Fin 52) → Data → Nat
  | [], _ => 0
  | p::ps, d => (2*(d.stacks p).length+3)+clearCost ps (clearedOne p d)

def initialCost (ps : List (Fin 52)) (d : Data) : Nat :=
  (ps.map (fun p => 2*(d.stacks p).length+3)).sum

theorem clearMany_eval (ps : List (Fin 52)) (d : Data) :
    Eval (clearMany ps) (clearCost ps d) d (clearedMany ps d) := by
  induction ps generalizing d with
  | nil => exact .base (.skip d)
  | cons p ps ih => exact (clearOne_eval p d).seq (ih (clearedOne p d))

theorem clearedMany_stack (ps : List (Fin 52)) (d : Data) (i : Fin 52) :
    (clearedMany ps d).stacks i = if i ∈ ps then [] else d.stacks i := by
  induction ps generalizing d with
  | nil => simp [clearedMany]
  | cons p ps ih =>
    rw [clearedMany,ih]
    by_cases h : i ∈ ps
    · simp [h,List.mem_cons]
    · by_cases hi : i = p
      · subst i
        simp [h,clearedOne,StackRoutines.clearStacks]
      · simp [h,hi,clearedOne,StackRoutines.clearStacks]

theorem initialCost_mono (ps : List (Fin 52)) (a b : Data)
    (h : ∀ i, (a.stacks i).length ≤ (b.stacks i).length) :
    initialCost ps a ≤ initialCost ps b := by
  induction ps with
  | nil => simp [initialCost]
  | cons p ps ih =>
    change 2*(a.stacks p).length+3+initialCost ps a ≤
      2*(b.stacks p).length+3+initialCost ps b
    have hp := h p
    omega

theorem clearCost_le (ps : List (Fin 52)) (d : Data) :
    clearCost ps d ≤ initialCost ps d := by
  induction ps generalizing d with
  | nil => simp [clearCost,initialCost]
  | cons p ps ih =>
    have h := ih (clearedOne p d)
    have hm := initialCost_mono ps (clearedOne p d) d (by
      intro i
      by_cases hi : i = p
      · subst i; simp [clearedOne,StackRoutines.clearStacks]
      · simp [clearedOne,StackRoutines.clearStacks,hi])
    change 2*(d.stacks p).length+3+clearCost ps (clearedOne p d) ≤
      2*(d.stacks p).length+3+initialCost ps d
    omega

/-- Write one actual false terminator; no serialization primitive. -/
def seedOne (p : Fin 52) : Code :=
  .seq (.base (.atom (.set 62 false))) (.base (.atom (.push p 62)))

def seededOne (p : Fin 52) (d : Data) : Data :=
  (StructuredProgram.Atom.push p (62 : Fin 68)).eval
    ((StructuredProgram.Atom.set (62 : Fin 68) false).eval d)

theorem seedOne_eval (p : Fin 52) (d : Data) :
    Eval (seedOne p) 2 d (seededOne p d) :=
  (Eval.base (StructuredProgram.Eval.atom _ d)).seq
    (Eval.base (StructuredProgram.Eval.atom _
      ((StructuredProgram.Atom.set (62 : Fin 68) false).eval d)))

theorem seededOne_stack (p i : Fin 52) (d : Data) :
    (seededOne p d).stacks i = if i = p then false::d.stacks i else d.stacks i := by
  by_cases h : i = p <;>
    simp [seededOne,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,h]

def seedMany : List (Fin 52) → Code
  | [] => .base .skip
  | p::ps => .seq (seedOne p) (seedMany ps)

def seededMany : List (Fin 52) → Data → Data
  | [], d => d
  | p::ps, d => seededMany ps (seededOne p d)

theorem seedMany_eval (ps : List (Fin 52)) (d : Data) :
    Eval (seedMany ps) (2*ps.length) d (seededMany ps d) := by
  induction ps generalizing d with
  | nil => exact .base (.skip d)
  | cons p ps ih =>
    have h := (seedOne_eval p d).seq (ih (seededOne p d))
    rw [show 2*(p::ps).length = 2+2*ps.length by simp only [List.length_cons]; omega]
    exact h

theorem seededMany_stack (ps : List (Fin 52)) (hd : ps.Nodup) (d : Data) (i : Fin 52) :
    (seededMany ps d).stacks i = if i ∈ ps then false::d.stacks i else d.stacks i := by
  induction ps generalizing d with
  | nil => simp [seededMany]
  | cons p ps ih =>
    have hn := List.nodup_cons.mp hd
    rw [seededMany,ih hn.2,seededOne_stack]
    by_cases h : i = p
    · subst i; simp [hn.1]
    · by_cases hm : i ∈ ps <;> simp [h,hm,List.mem_cons]

def rowPorts : List (Fin 52) := List.finRange 52
def terminators : List (Fin 52) := [0,10,36,49]
def command : Code := .seq (clearMany rowPorts) (seedMany terminators)
def resetState (d : Data) : Data := seededMany terminators (clearedMany rowPorts d)

theorem resetState_stack (d : Data) (i : Fin 52) :
    (resetState d).stacks i = if i ∈ terminators then [false] else [] := by
  rw [resetState,seededMany_stack terminators (by decide),clearedMany_stack]
  have hi : i ∈ rowPorts := by simp [rowPorts]
  simp [hi]

/-- This is the exact zero accumulator and empty right archive contract
used by the measured multiplication and signed-accumulation machines. -/
theorem reset_ready (d : Data) :
    MeasuredPolynomialProduct.ready [] (resetState d) [] ∧
      (resetState d).stacks 51 = [] := by
  have h := resetState_stack d
  have h0 : (resetState d).stacks 0 = [false] := by simpa [terminators] using h 0
  have h10 : (resetState d).stacks 10 = [false] := by simpa [terminators] using h 10
  have h36 : (resetState d).stacks 36 = [false] := by simpa [terminators] using h 36
  have h49 : (resetState d).stacks 49 = [false] := by simpa [terminators] using h 49
  have hlo (i : Fin 46) (hi : i.val < 24) (h0' : i ≠ 0) (h10' : i ≠ 10) :
      (PairReplay.view (resetState d)).stacks i = [] := by
    change (resetState d).stacks (PairReplay.stackMap i) = []
    rw [h]
    have hn : ¬ PairReplay.stackMap i ∈ terminators := by
      simp only [terminators,List.mem_cons,List.not_mem_nil,or_false]
      rintro (he|he|he|he)
      · exact h0' (Fin.ext (congrArg (fun j : Fin 52 => j.val) he))
      · exact h10' (Fin.ext (congrArg (fun j : Fin 52 => j.val) he))
      · have hh := congrArg Fin.val he
        change i.val = 36 at hh
        omega
      · have hh := congrArg Fin.val he
        change i.val = 49 at hh
        omega
    simp [hn]
  have hhi (i : Fin 46) (hi : 24 ≤ i.val) (_ : i ≠ 24) (_ : i ≠ 35) (h36' : i ≠ 36) :
      (PairReplay.view (resetState d)).stacks i = [] := by
    change (resetState d).stacks (PairReplay.stackMap i) = []
    rw [h]
    have hn : ¬ PairReplay.stackMap i ∈ terminators := by
      simp only [terminators,List.mem_cons,List.not_mem_nil,or_false]
      rintro (he|he|he|he)
      · have hh := congrArg Fin.val he
        change i.val = 0 at hh
        omega
      · have hh := congrArg Fin.val he
        change i.val = 10 at hh
        omega
      · exact h36' (Fin.ext (congrArg (fun j : Fin 52 => j.val) he))
      · have hh := congrArg Fin.val he
        change i.val = 49 at hh
        have hb := i.isLt
        omega
    simp [hn]
  refine ⟨⟨⟨?_,h10,hlo,h36,hhi⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact h0
  · simpa [terminators] using h 35
  · simpa [terminators] using h 24
  · simpa [terminators] using h 46
  · simpa [terminators] using h 47
  · simpa [terminators] using h 48
  · exact h49
  · simpa [terminators] using h 50
  · simpa [terminators] using h 51

theorem command_eval (d : Data) :
    ∃ t, t ≤ initialCost rowPorts d+8 ∧ Eval command t d (resetState d) ∧
      MeasuredPolynomialProduct.ready [] (resetState d) [] ∧
      (resetState d).stacks 51 = [] := by
  refine ⟨clearCost rowPorts d+8,Nat.add_le_add_right (clearCost_le rowPorts d) 8,?_,reset_ready d⟩
  exact (clearMany_eval rowPorts d).seq (seedMany_eval terminators (clearedMany rowPorts d))

#print axioms clearMany_eval
#print axioms clearCost_le
#print axioms seedMany_eval
#print axioms reset_ready
#print axioms command_eval
end GIR.Complexity.ProducerRowReset
