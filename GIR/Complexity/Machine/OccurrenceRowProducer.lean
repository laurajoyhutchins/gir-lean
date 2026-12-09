import GIR.Complexity.Machine.OccurrenceVariableLoop

namespace GIR.Complexity.OccurrenceReductionMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines
open SubexpNormalizeProgram (filterState reverseRecords_eval reverseRecords_budget)
open OccurrenceGroupProducer (groupWords scanCost)
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

/-! Exact input/output composition. All the following estimates refer to
the original fixed command. No host-side reduction or uncharged record
generation is inserted. -/
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

def originalRecords {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) : List (List Bool) :=
  F.flatten.map originalWord

theorem originalRecords_sizes {n B : Nat}
    (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) (hn : n ≤ B) :
    (originalRecords F).length = F.flatten.length ∧
    ∀ w ∈ originalRecords F, w.length ≤ B+1 := by
  refine ⟨List.length_map originalWord,?_⟩
  intro w hw
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
  unfold originalWord
  rw [Encoding.length_encodeNat]
  have := l.variable.isLt
  omega

set_option maxHeartbeats 5000000 in
theorem rowProducer_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (d : Data) (B : Nat) (hn : n ≤ B) (hq : F.flatten.length ≤ B)
    (h0 : d.stacks 0 = []) (h1 : d.stacks 1 = [])
    (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = [])
    (h5 : d.stacks 5 = [false]) (h6 : d.stacks 6 = [false])
    (h7 : d.stacks 7 = Encoding.encodeList rawRow F)
    (h8 : d.stacks 8 = []) (h9 : d.stacks 9 = [false]) :
    ∃ t e, t ≤ 302*(B+1)*(F.flatten.length+F.length)+3 ∧
      Eval rowProducer t d e ∧
      e.stacks = Function.update
        (Function.update (Function.update (Function.update d.stacks 2
          (List.replicate (2*F.flatten.length) true))
          6 (Encoding.encodeList id (originalRecords F).reverse))
          7 []) 9 (Encoding.encodeList id (numberedRows F 0).reverse) := by
  let reg := regs 3 (by decide)
  let a := state10 (d.regs 0) (d.regs 1) (d.regs 2) [] [] [] [] [] [false] [false]
    (Encoding.encodeList rawRow F) [] [false]
  have ha : projectState reg rowPorts d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact h9
  obtain ⟨t,z,ht,h⟩ := OccurrenceProducer.visitFormula_polynomial F 0
    (d.regs 0) (d.regs 1) (d.regs 2) [] [] [] B hn (by omega)
  simp only [List.append_nil,Nat.zero_add,Nat.mul_zero,List.replicate_zero] at h
  let b := state10 false true z [] [] (List.replicate (2*F.flatten.length) true) [] []
    [false] (Encoding.encodeList id (originalRecords F).reverse) [] []
    (Encoding.encodeList id (numberedRows F 0).reverse)
  have tr := compiled_halt_trace h 7 9
  change Trace (compiled OccurrenceProducer.visitFormula 7 9) _
    (a.withPC (some (compiled OccurrenceProducer.visitFormula 7 9).entry)) (b.withPC none) at tr
  rw [← ha] at tr
  let e := embedState reg rowPorts d b
  have he := eval_call_from_state (compiled OccurrenceProducer.visitFormula 7 9)
    reg rowPorts d reg.injective rowPorts.injective tr
  refine ⟨t+1,e,by omega,he,?_⟩
  funext j
  by_cases hin : ∃ k, rowPorts k = j
  · obtain ⟨k,rfl⟩ := hin
    rw [embedState_stack reg rowPorts d b rowPorts.injective]
    fin_cases k <;>
      simp [b,state10,rowPorts,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,Fin.castLEEmb]
  · rw [embedState_stack_frame reg rowPorts d b j hin]
    have h2' : j ≠ 2 := by intro h; subst j; exact hin ⟨2,rfl⟩
    have h6' : j ≠ 6 := by intro h; subst j; exact hin ⟨6,rfl⟩
    have h7' : j ≠ 7 := by intro h; subst j; exact hin ⟨7,rfl⟩
    have h9' : j ≠ 9 := by intro h; subst j; exact hin ⟨9,rfl⟩
    simp [h2',h6',h7',h9']

end GIR.Complexity.OccurrenceReductionMachine
