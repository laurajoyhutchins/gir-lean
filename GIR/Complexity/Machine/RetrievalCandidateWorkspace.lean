import GIR.Complexity.Machine.ProducerWorkspaceReset

/-! Fixed candidate workspace boundary. Cleanup is measured on actual
incoming scratch, while archive, parser and accumulator ports are retained. -/
namespace GIR.Complexity.RetrievalCandidateTraversal
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := StructuredProgram.State 42 48
abbrev Code := Cmd 42 48

def workPorts : List (Fin 48) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,
   25,26,27,28,29,30,31,32,33,34,35,41,42,46,47]

def resetRegs : List (Fin 42) := [8,9,10,11,12,13,14,15]
def setFalse : List (Fin 42) → Code := ProducerWorkspaceReset.setFalse
def reset : Code :=
  .seq (ProducerFieldLoader.clearMany 34 35 workPorts) (setFalse resetRegs)

def workBits (a : Data) : Nat := (workPorts.map (fun i => (a.stacks i).length)).sum

theorem protected_workPorts :
    ∀ i ∈ workPorts, i ≠ 24 ∧ i ≠ 36 ∧ i ≠ 37 ∧ i ≠ 38 ∧ i ≠ 39 ∧
      i ≠ 40 ∧ i ≠ 43 ∧ i ≠ 44 ∧ i ≠ 45 := by decide

theorem reset_allowance (a : Data) :
    ProducerWorkspaceReset.allowance workPorts resetRegs a = 2*workBits a+125 := by
  have h (is : List (Fin 48)) : (is.map (fun i => 2*(a.stacks i).length+3)).sum =
      2*(is.map (fun i => (a.stacks i).length)).sum+3*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      omega
  unfold ProducerWorkspaceReset.allowance workBits
  rw [h]
  have hp : workPorts.length = 39 := by decide
  have hr : resetRegs.length = 8 := by decide
  rw [hp,hr]

/-- Actual fixed reset, with the exact workspace cleared and all protected
ports unchanged. No assumption that the previous candidate left scratch empty. -/
theorem reset_eval (a : Data) :
    ∃ n b, Eval reset n a b ∧ n ≤ 2*workBits a+125 ∧
      (∀ i : Fin 48, b.stacks i = if i ∈ workPorts then [] else a.stacks i) ∧
      (∀ j ∈ resetRegs, b.regs j = false) ∧
      (∀ j : Fin 42, j ∉ resetRegs → j ≠ 34 → j ≠ 35 → b.regs j = a.regs j) := by
  obtain ⟨n,b,he,hn,hs,hr,hf⟩ := ProducerWorkspaceReset.command_eval 34 35 workPorts resetRegs a
  rw [reset_allowance] at hn
  exact ⟨n,b,he,hn,hs,hr,hf⟩


/-- Each concrete bit instruction grows any one stack by at most one bit.
This is a per-port bound: the growing output archive cannot inflate the
scratch-space allowance. -/
theorem instr_stack_growth {r s l : Nat} (instr : Instr r s l) (a : Cfg r s l) (j : Fin s) :
    ((execInstr instr a).stacks j).length ≤ (a.stacks j).length+1 := by
  cases instr <;> simp only [execInstr] <;> try omega
  · rename_i k src next
    by_cases h : j = k
    · subst j; simp
    · rw [Function.update_of_ne h]; omega
  · rename_i k value present next
    by_cases h : j = k
    · subst j; simp [List.length_tail]
      omega
    · rw [Function.update_of_ne h]; omega

theorem step_stack_growth {r s l : Nat} (p : Program r s l) {a b : Cfg r s l}
    (h : step p a = some b) (j : Fin s) :
    (b.stacks j).length ≤ (a.stacks j).length+1 := by
  cases hp : a.pc with
  | none => simp [step,hp] at h
  | some label =>
    simp [step,hp] at h
    rw [← h]
    exact instr_stack_growth _ _ _

theorem trace_stack_growth {r s l : Nat} (p : Program r s l) {a b : Cfg r s l} {n : Nat}
    (h : Trace p n a b) (j : Fin s) :
    (b.stacks j).length ≤ (a.stacks j).length+n := by
  induction h with
  | refl a => simp
  | cons hs ht ih =>
    have hstep := step_stack_growth p hs j
    omega

theorem workBits_le (a : Data) (W : Nat)
    (h : ∀ j ∈ workPorts, (a.stacks j).length ≤ W) :
    workBits a ≤ workPorts.length*W := by
  have aux : ∀ l : List (Fin 48), (∀ j ∈ l, (a.stacks j).length ≤ W) →
      (l.map (fun j => (a.stacks j).length)).sum ≤ l.length*W := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
      intro hj
      have hj0 := hj j (by simp)
      have hs := ih (fun i hi => hj i (by simp [hi]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact aux workPorts h

#print axioms trace_stack_growth
#print axioms workBits_le

#print axioms reset_allowance
#print axioms reset_eval
end GIR.Complexity.RetrievalCandidateTraversal
