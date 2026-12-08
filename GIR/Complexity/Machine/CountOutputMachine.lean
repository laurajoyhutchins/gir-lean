import GIR.Complexity.Machine.PolynomialMachine
import OAI.Algorithms.SubexponentialSAT.SaturatingSubtractionProgram

/-! Final canonical output for the globally nonnegative signed count.
This command preserves both magnitude buckets. Saturating subtraction is
only identified with the signed count under the explicit nonnegativity
hypothesis; individual contractions may be negative. -/
namespace GIR.Complexity.Machine.CountOutputMachine
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open TermHeaderMachine (Data Code)
open TermContributionMachine (totals)

abbrev Sub := SaturatingSubtractionProgram.Data

def regs : Fin 8 → Fin 16 := Fin.castAdd 8
def subStacks : Fin 8 → Fin 12 := ![7,8,4,1,2,3,9,10]
theorem regs_injective : Function.Injective regs := Fin.castAdd_injective 8 8
theorem stacks_injective : Function.Injective subStacks := by decide

def normRegs : Fin 3 ↪ Fin 16 := ⟨Fin.castAdd 13,Fin.castAdd_injective 3 13⟩
def normStacks : Fin 3 ↪ Fin 12 := ⟨![4,1,2],by decide⟩

def ready (d : Data) : Prop :=
  ∀ i : Fin 12, i ∈ ([4,1,2,3,9,10] : List (Fin 12)) → d.stacks i = []

def subtract : Code := .call (ProgramLinking.liftProgram SaturatingSubtractionProgram.program regs subStacks)
def normalize : Code := .call (ProgramLinking.liftProgram CanonicalWordProgram.normalizeUnsignedProgram normRegs normStacks)
def command : Code := .seq subtract normalize

theorem subtract_eval (d : Data) (hr : ready d) :
    ∃ t e, Eval subtract t d e ∧
      t ≤ 100*((d.stacks 7).length+(d.stacks 8).length+1) ∧
      BinaryArithmetic.toNat (e.stacks 4) = (totals d).positive-(totals d).negative ∧
      (e.stacks 4).length ≤ (d.stacks 7).length+(d.stacks 8).length ∧
      (∀ i : Fin 12, i ∈ ([1,2,3,9,10] : List (Fin 12)) → e.stacks i = []) ∧
      (∀ i : Fin 12, i ≠ 4 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 9 → i ≠ 10 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 16, (¬ ∃ j, regs j = i) → e.regs i = d.regs i) := by
  let a := SaturatingSubtractionProgram.state (d.regs ∘ regs) (d.stacks 7) (d.stacks 8) []
  obtain ⟨word,⟨t,ht,htrace⟩,hv,hl⟩ := SaturatingSubtractionProgram.program_runs
    (d.regs ∘ regs) (d.stacks 7) (d.stacks 8)
  let b := SaturatingSubtractionProgram.state (fun _ => false) (d.stacks 7) (d.stacks 8) word
  have hstart : embedState regs subStacks d a = d := by
    apply embedState_eq_of_ports regs subStacks d d a regs_injective stacks_injective
    · intro i; rfl
    · intro i hi; rfl
    · intro i
      fin_cases i
      · rfl
      · rfl
      all_goals exact hr _ (by decide)
    · intro i hi; rfl
  let e := embedState regs subStacks d b
  have he := eval_call_lifted SaturatingSubtractionProgram.program regs subStacks d regs_injective stacks_injective htrace
  change Eval subtract t (embedState regs subStacks d a) e at he
  rw [hstart] at he
  have hout : e.stacks 4 = word := embedState_stack regs subStacks d b stacks_injective 2
  refine ⟨t,e,he,ht,?_,by rw [hout]; exact hl,?_,?_,?_⟩
  · rw [hout,hv]
    simp [totals,TermContributionMachine.restrict,TermContributionMachine.stackMap,
      GeographicAccumulator.totals,Function.comp_def,CounterPrograms.value_eq_toNat]
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact embedState_stack regs subStacks d b stacks_injective 3
    · exact embedState_stack regs subStacks d b stacks_injective 4
    · exact embedState_stack regs subStacks d b stacks_injective 5
    · exact embedState_stack regs subStacks d b stacks_injective 6
    · exact embedState_stack regs subStacks d b stacks_injective 7
  · intro i h4 h1 h2 h3 h9 h10
    by_cases h7 : i = 7
    · subst i; exact embedState_stack regs subStacks d b stacks_injective 0
    by_cases h8 : i = 8
    · subst i; exact embedState_stack regs subStacks d b stacks_injective 1
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    fin_cases j
    · exact h7 hj.symm
    · exact h8 hj.symm
    · exact h4 hj.symm
    · exact h1 hj.symm
    · exact h2 hj.symm
    · exact h3 hj.symm
    · exact h9 hj.symm
    · exact h10 hj.symm
  · exact fun i hi => embedState_register_frame regs subStacks d b i hi

theorem normalize_eval (d : Data) (h1 : d.stacks 1 = []) (h2 : d.stacks 2 = []) :
    ∃ t e, Eval normalize t d e ∧ t ≤ 17*(d.stacks 4).length+29 ∧
      e.stacks 4 = binaryNat (BinaryArithmetic.toNat (d.stacks 4)) ∧
      e.stacks 1 = [] ∧ e.stacks 2 = [] ∧
      (∀ i : Fin 12, i ≠ 4 → i ≠ 1 → i ≠ 2 → e.stacks i = d.stacks i) := by
  let a := CanonicalWordProgram.state (d.regs ∘ normRegs) (d.stacks 4) []
  have hstart : embedState normRegs normStacks d a = d := by
    apply embedState_eq_of_ports normRegs normStacks d d a normRegs.injective normStacks.injective
    · intro i; rfl
    · intro i hi; rfl
    · intro i; fin_cases i
      · rfl
      · exact h1
      · exact h2
    · intro i hi; rfl
  obtain ⟨t,ht,he⟩ := CanonicalWordProgram.normalizeUnsigned_call normRegs normStacks d
    (d.regs ∘ normRegs) (d.stacks 4)
  let b := CanonicalWordProgram.state CanonicalWordProgram.zeroRegs
    (binaryNat (CounterPrograms.value (d.stacks 4))) []
  let e := embedState normRegs normStacks d b
  change Eval normalize t (embedState normRegs normStacks d a) e at he
  rw [hstart] at he
  refine ⟨t,e,he,ht,?_,?_,?_,?_⟩
  · have hh := embedState_stack normRegs normStacks d b normStacks.injective 0
    change e.stacks 4 = binaryNat (CounterPrograms.value (d.stacks 4)) at hh
    simpa only [CounterPrograms.value_eq_toNat] using hh
  · exact embedState_stack normRegs normStacks d b normStacks.injective 1
  · exact embedState_stack normRegs normStacks d b normStacks.injective 2
  · intro i h4 h1 h2
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    fin_cases j
    · exact h4 hj.symm
    · exact h1 hj.symm
    · exact h2 hj.symm

theorem command_eval (d : Data) (hr : ready d) (hn : 0 ≤ (totals d).value) :
    ∃ t e, Eval command t d e ∧
      t ≤ 117*((d.stacks 7).length+(d.stacks 8).length+1)+12 ∧
      e.stacks 4 = binaryNat (totals d).value.toNat ∧
      (∀ i : Fin 12, i ∈ ([1,2,3,9,10] : List (Fin 12)) → e.stacks i = []) ∧
      (∀ i : Fin 12, i ≠ 4 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 9 → i ≠ 10 → e.stacks i = d.stacks i) := by
  obtain ⟨t,a,ha,ht,hv,hl,hc,hf,_⟩ := subtract_eval d hr
  obtain ⟨u,e,he,hu,hout,h1,h2,hframe⟩ := normalize_eval a (hc 1 (by decide)) (hc 2 (by decide))
  refine ⟨t+u,e,ha.seq he,by omega,?_,?_,?_⟩
  · rw [hout,hv]
    congr 1
    unfold SignedTotals.value at hn ⊢
    omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    all_goals rw [hframe _ (by decide) (by decide) (by decide)]; exact hc _ (by decide)
  · intro i h4 h1 h2 h3 h9 h10
    exact (hframe i h4 h1 h2).trans (hf i h4 h1 h2 h3 h9 h10)

def program := compiled command 7 4

theorem program_execution (d : Data) (hr : ready d) (hn : 0 ≤ (totals d).value) :
    ∃ (t : Nat) (e : Data), Trace program t (d.withPC (some program.entry)) (e.withPC none) ∧
      t ≤ 117*((d.stacks 7).length+(d.stacks 8).length+1)+13 ∧
      e.stacks 4 = binaryNat (totals d).value.toNat ∧
      (∀ i : Fin 12, i ≠ 4 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 9 → i ≠ 10 → e.stacks i = d.stacks i) := by
  obtain ⟨t,e,he,ht,hout,_,hf⟩ := command_eval d hr hn
  exact ⟨t+1,e,compiled_halt_trace he 7 4,by omega,hout,hf⟩

#print axioms subtract_eval
#print axioms normalize_eval
#print axioms command_eval
#print axioms program_execution
end GIR.Complexity.Machine.CountOutputMachine
