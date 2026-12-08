import OAI.Algorithms.SubexponentialSAT.BitProgram

/-! Local prefix bound and exact persistent-stack framing for a fixed
finite instruction table. Unlike a bound on the whole traversal time,
this charges only the local subroutine trace. -/
namespace GIR.Complexity.FinalizerStackFrame
open OAI.Algorithms.SubexponentialSAT.BitProgram

/-- A stack is touched only by a push or a pop explicitly targeting it. -/
def touches {r s l : Nat} (instr : Instr r s l) (i : Fin s) : Bool :=
  match instr with
  | .push j _ _ => j == i
  | .pop j _ _ _ => j == i
  | _ => false

theorem instruction_stack_frame {r s l : Nat} (instr : Instr r s l)
    (c : Cfg r s l) (i : Fin s) (h : touches instr i = false) :
    (execInstr instr c).stacks i = c.stacks i := by
  cases instr <;> simp_all [touches, execInstr, Ne.symm]

theorem instruction_stack_growth {r s l : Nat} (instr : Instr r s l)
    (c : Cfg r s l) (i : Fin s) :
    ((execInstr instr c).stacks i).length ≤ (c.stacks i).length+1 := by
  cases instr <;> simp [execInstr]
  case push j src next =>
    by_cases h : i = j
    · subst i; simp
    · simp [Function.update_of_ne h]
  case pop j value present next =>
    by_cases h : i = j
    · subst i; simp; cases c.stacks j <;> simp
    · simp [Function.update_of_ne h]

/-- A fixed instruction table that never writes a particular stack
preserves it throughout every prefix, not just at the return boundary. -/
theorem trace_stack_frame {r s l : Nat} (p : Program r s l) (i : Fin s)
    (hframe : ∀ label, touches (p.code label) i = false)
    {t : Nat} {c d : Cfg r s l} (h : Trace p t c d) :
    d.stacks i = c.stacks i := by
  induction h with
  | refl => rfl
  | cons hs ht ih =>
    rename_i k a b z
    cases hp : a.pc with
    | none => simp [step, hp] at hs
    | some label =>
      simp [step, hp] at hs
      rw [← hs] at ih
      exact ih.trans (instruction_stack_frame _ _ _ (hframe label))

/-- Every stack at a local prefix grows by at most one cell per actual
instruction. This lemma uses no aggregate allocation or heap oracle. -/
theorem trace_stack_growth {r s l : Nat} (p : Program r s l) (i : Fin s)
    {t : Nat} {c d : Cfg r s l} (h : Trace p t c d) :
    (d.stacks i).length ≤ (c.stacks i).length+t := by
  induction h with
  | refl => simp
  | cons hs ht ih =>
    rename_i k a b z
    cases hp : a.pc with
    | none => simp [step, hp] at hs
    | some label =>
      simp [step, hp] at hs
      rw [← hs] at ih
      have hb := instruction_stack_growth (p.code label) a i
      omega

/-- Untouched persistent stacks keep their original bound; only the
assigned local stacks incur the local instruction allowance. -/
theorem prefix_bound {r s l : Nat} (p : Program r s l) (localPort : Fin s → Prop)
    (hframe : ∀ i, ¬ localPort i → ∀ label, touches (p.code label) i = false)
    {t T B W : Nat} {c d : Cfg r s l} (ht : t ≤ T) (h : Trace p t c d)
    (hB : ∀ i, (c.stacks i).length ≤ B)
    (hW : ∀ i, localPort i → (c.stacks i).length ≤ W) :
    ∀ i, (d.stacks i).length ≤ max B (W+T) := by
  intro i
  by_cases hi : localPort i
  · have hg := trace_stack_growth p i h
    have hw := hW i hi
    have hm := Nat.le_max_right B (W+T)
    omega
  · rw [trace_stack_frame p i (hframe i hi) h]
    exact Nat.le_trans (hB i) (Nat.le_max_left _ _)

#print axioms instruction_stack_frame
#print axioms instruction_stack_growth
#print axioms trace_stack_frame
#print axioms trace_stack_growth
#print axioms prefix_bound
end GIR.Complexity.FinalizerStackFrame
