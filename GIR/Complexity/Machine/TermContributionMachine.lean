import GIR.Complexity.Machine.TermHeaderMachine
import GIR.Complexity.Machine.GeographicAccumulator

/-! Measured contribution dispatch once runtime ownership has been determined.
The owner flag is a local register, not part of the term record. -/
namespace GIR.Complexity.Machine.TermContributionMachine
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open TermHeaderMachine (Data Code)

def regs : Fin 8 → Fin 16 := ![0,1,2,3,4,5,6,12]
def stackMap : Fin 4 → Fin 12 := ![7,8,4,9]
theorem regs_injective : Function.Injective regs := by decide
theorem stacks_injective : Function.Injective stackMap := by decide

def restrict (d : Data) : GeographicAccumulator.Data := ⟨d.regs ∘ regs,d.stacks ∘ stackMap⟩
def totals (d : Data) : SignedTotals := GeographicAccumulator.totals (restrict d)
def addOwned : Code := .call (ProgramLinking.liftProgram GeographicAccumulator.program regs stackMap)
def skipUnowned : Code := .call (StackRoutines.clearProgram 4 0 1)
def command : Code := .ite 11 addOwned skipUnowned

theorem addOwned_eval (d : Data) (hclean : d.stacks 9 = []) :
    ∃ t e, Eval addOwned t d e ∧
      t ≤ 33*(max (max (d.stacks 7).length (d.stacks 8).length) (d.stacks 4).length+1)+33 ∧
      totals e = (totals d).push (d.regs 12) (CounterPrograms.value (d.stacks 4)) ∧
      e.stacks 4 = [] ∧ e.stacks 9 = [] ∧
      (∀ i : Fin 12, i ≠ 7 → i ≠ 8 → i ≠ 4 → i ≠ 9 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 16, (¬ ∃ j, regs j = i) → e.regs i = d.regs i) := by
  let a := restrict d
  have ha : a.stacks 3 = [] := hclean
  obtain ⟨t,b,he,ht,hv,h2,h3⟩ := GeographicAccumulator.command_eval a ha
  have hstart : embedState regs stackMap d a = d := by
    apply embedState_eq_of_ports regs stackMap d d a regs_injective stacks_injective <;> intros <;> rfl
  let e := embedState regs stackMap d b
  have hcall := eval_call_lifted GeographicAccumulator.program regs stackMap d regs_injective stacks_injective
    (compiled_halt_trace he 0 0)
  change Eval addOwned (t+1) (embedState regs stackMap d a) e at hcall
  rw [hstart] at hcall
  have hlocal : restrict e = b := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      exact embedState_register regs stackMap d b regs_injective i
    · funext i
      exact embedState_stack regs stackMap d b stacks_injective i
  refine ⟨t+1,e,hcall,?_,?_,?_,?_,?_,?_⟩
  · change t ≤ 33*(max (max (d.stacks 7).length (d.stacks 8).length) (d.stacks 4).length+1)+32 at ht
    omega
  · unfold totals
    rw [hlocal]
    exact hv
  · exact (embedState_stack regs stackMap d b stacks_injective 2).trans h2
  · exact (embedState_stack regs stackMap d b stacks_injective 3).trans h3
  · intro i h7 h8 h4 h9
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    fin_cases j
    · exact h7 hj.symm
    · exact h8 hj.symm
    · exact h4 hj.symm
    · exact h9 hj.symm
  · exact fun i hi => embedState_register_frame regs stackMap d b i hi

theorem command_eval (d : Data) (hclean : d.stacks 9 = []) :
    ∃ t e, Eval command t d e ∧
      t ≤ 33*(max (max (d.stacks 7).length (d.stacks 8).length) (d.stacks 4).length+1)+34 ∧
      totals e = (if d.regs 11 then (totals d).push (d.regs 12) (CounterPrograms.value (d.stacks 4)) else totals d) ∧
      e.stacks 4 = [] ∧ e.stacks 9 = [] ∧
      (∀ i : Fin 12, i ≠ 7 → i ≠ 8 → i ≠ 4 → i ≠ 9 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 16, i ≠ 0 → i ≠ 1 → (¬ ∃ j, regs j = i) → e.regs i = d.regs i) := by
  cases hf : d.regs 11 with
  | true =>
    obtain ⟨t,e,he,ht,hv,h4,h9,hs,hr⟩ := addOwned_eval d hclean
    exact ⟨t+1,e,.ite_true hf he,by omega,by simpa [hf] using hv,h4,h9,hs,fun i _ _ hi => hr i hi⟩
  | false =>
    let e : Data := ⟨readRegs d.regs 0 1 none,StackRoutines.clearStacks 4 d.stacks⟩
    have he : Eval skipUnowned (2*(d.stacks 4).length+3) d e := by
      exact .call _ (ListRegisterProgram.clear_run 4 0 1 d.regs d.stacks)
    refine ⟨_,e,.ite_false hf he,?_,?_,?_,?_,?_,?_⟩
    · have h := Nat.le_max_right (max (d.stacks 7).length (d.stacks 8).length) (d.stacks 4).length
      omega
    · simp [totals,restrict,GeographicAccumulator.totals,stackMap,e,StackRoutines.clearStacks,Function.comp_def]
    · simp [e,StackRoutines.clearStacks]
    · simp [e,StackRoutines.clearStacks,hclean]
    · intro i h7 h8 h4 h9
      simp [e,StackRoutines.clearStacks,h4]
    · intro i h0 h1 hi
      simp [e,readRegs,h0,h1]

#print axioms addOwned_eval
#print axioms command_eval
end GIR.Complexity.Machine.TermContributionMachine
