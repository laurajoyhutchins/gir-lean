import GIR.Complexity.OwnerCursorMachine
import GIR.Complexity.TermIteration

/-! Actual term callback, from a complete reversed record to exact signed
accumulator update. No ownership or arithmetic oracle enters the command. -/
namespace GIR.Complexity.TermMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls BinaryArithmetic ProgramEncoding
open TermHeaderMachine (Data Code)
open TermContributionMachine (totals)

def command : Code := .seq TermHeaderMachine.command
  (.seq OwnerCursorMachine.command TermContributionMachine.command)

def ready (cap : List Bool) (axis : Nat) (d : Data) : Prop :=
  d.stacks 5 = cap ∧ (d.stacks 6).length = axis+1 ∧
  (∀ i : Fin 12, i ∈ ([2,3,4,9,10,11] : List (Fin 12)) → d.stacks i = [])

def cost (cap : List Bool) (axis : Nat) (w : TermWords) (L : Nat) : Nat :=
  3*w.payload.length+9*w.magnitude.length+11 +
  ((17*cap.length+52)*((encodeRecords w.coordinates).length+1)+9*(axis+1)+12) +
  (33*(max L w.magnitude.length+1)+34)

theorem select_exact (cap : List Bool) (axis : Nat) (w : TermWords) :
    decide (w.coordinates.findIdx? (OwnerRecords.low cap) = some axis) =
      ownerScan (toNat cap) axis w.term.1 := by
  rw [ownerScan_beq,owner_eq_findIdx]
  simp only [TermWords.term,List.findIdx?_map,Function.comp_def]
  change decide (w.coordinates.findIdx? (OwnerRecords.low cap) = some axis) = (w.coordinates.findIdx? (OwnerRecords.low cap) == some axis)
  apply Bool.eq_iff_iff.mpr
  simp

theorem push_exact (s : SignedTotals) (w : TermWords) :
    s.push w.negative (CounterPrograms.value w.magnitude) = s.addInt w.term.2 := by
  rw [CounterPrograms.value_eq_toNat]
  unfold SignedTotals.addInt TermWords.term
  cases hn : w.negative
  · simp [show ¬ (toNat w.magnitude : Int) < 0 by omega]
  · by_cases hz : toNat w.magnitude = 0
    · simp [hz,SignedTotals.push]
    · have hpos : 0 < toNat w.magnitude := by omega
      simp [hpos]

/-- All three stages are actual commands in a common fixed layout. The
state-dependent length bound is explicit; the outer fold must bound both
magnitude buckets, rather than the possibly cancelled signed difference. -/
theorem command_eval (cap : List Bool) (axis : Nat) (w : TermWords) (d : Data)
    (hr : ready cap axis d) (hp : d.stacks 1 = w.payload.reverse) :
    ∃ t e, Eval command t d e ∧
      t ≤ cost cap axis w (max (d.stacks 7).length (d.stacks 8).length) ∧
      termStep (toNat cap) axis (totals d) w.payload = some (totals e) ∧
      ready cap axis e ∧ e.stacks 1 = [] ∧ e.stacks 0 = d.stacks 0 ∧
      (∀ i : Fin 16, i ∈ ([13,14,15] : List (Fin 16)) → e.regs i = d.regs i) := by
  obtain ⟨a,ha,haSign,ha1,ha2,ha3,ha4,haSt,haReg⟩ := TermHeaderMachine.command_eval w d hp
    (hr.2.2 2 (by decide)) (hr.2.2 3 (by decide)) (hr.2.2 4 (by decide))
  have haInv : OwnerCursorMachine.invariant cap a := by
    change a.stacks 5 = cap ∧ a.stacks 1 = [] ∧ a.stacks 10 = [] ∧ a.stacks 11 = []
    refine ⟨(haSt 5 (by decide) (by decide) (by decide) (by decide)).trans hr.1,ha1,?_,?_⟩
    · exact (haSt 10 (by decide) (by decide) (by decide) (by decide)).trans (hr.2.2 10 (by decide))
    · exact (haSt 11 (by decide) (by decide) (by decide) (by decide)).trans (hr.2.2 11 (by decide))
  have haAxis : (a.stacks 6).length = axis+1 := by rw [haSt 6 (by decide) (by decide) (by decide) (by decide),hr.2.1]
  have ha9 := (haSt 9 (by decide) (by decide) (by decide) (by decide)).trans (hr.2.2 9 (by decide))
  obtain ⟨tb,b,hb,hbt,hbFlag,hbInv,hb2,hb3,hb9,hbSt,hbReg⟩ := OwnerCursorMachine.command_eval cap axis w.coordinates a haInv haAxis ha2 ha3 ha9
  obtain ⟨tc,e,hc,hct,hcVal,hc4,hc9,hcSt,hcReg⟩ := TermContributionMachine.command_eval b hb9
  have hb7 := (hbSt 7 (by decide)).trans (haSt 7 (by decide) (by decide) (by decide) (by decide))
  have hb8 := (hbSt 8 (by decide)).trans (haSt 8 (by decide) (by decide) (by decide) (by decide))
  have hb4 := (hbSt 4 (by decide)).trans ha4
  have hbSign := (hbReg 12 (by decide)).trans haSign
  have hbTotal : totals b = totals d := by
    simp [totals,TermContributionMachine.restrict,TermContributionMachine.stackMap,GeographicAccumulator.totals,Function.comp_def,hb7,hb8]
  have hbInv' : b.stacks 5 = cap ∧ b.stacks 1 = [] ∧ b.stacks 10 = [] ∧ b.stacks 11 = [] := hbInv
  refine ⟨_,e,ha.seq (hb.seq hc),?_,?_,?_,?_,?_,?_⟩
  · rw [hb7,hb8,hb4] at hct
    unfold cost
    omega
  · rw [termStep_payload,hcVal,hbFlag,select_exact,hbTotal,hbSign,hb4,push_exact]
  · refine ⟨(hcSt 5 (by decide) (by decide) (by decide) (by decide)).trans hbInv'.1,?_,?_⟩
    · rw [hcSt 6 (by decide) (by decide) (by decide) (by decide),hbSt 6 (by decide),haAxis]
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hcSt 2 (by decide) (by decide) (by decide) (by decide)).trans hb2
      · exact (hcSt 3 (by decide) (by decide) (by decide) (by decide)).trans hb3
      · exact hc4
      · exact hc9
      · exact (hcSt 10 (by decide) (by decide) (by decide) (by decide)).trans hbInv'.2.2.1
      · exact (hcSt 11 (by decide) (by decide) (by decide) (by decide)).trans hbInv'.2.2.2
  · exact (hcSt 1 (by decide) (by decide) (by decide) (by decide)).trans hbInv'.2.1
  · exact (hcSt 0 (by decide) (by decide) (by decide) (by decide)).trans ((hbSt 0 (by decide)).trans (haSt 0 (by decide) (by decide) (by decide) (by decide)))
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    all_goals exact (hcReg _ (by decide) (by decide) (by decide)).trans ((hbReg _ (by decide)).trans (haReg _ (by decide) (by decide) (by decide) (by decide)))

def program := compiled command 0 0

/-- A finite instruction table independent of the input word lengths. -/
theorem program_execution (cap : List Bool) (axis : Nat) (w : TermWords) (d : Data)
    (hr : ready cap axis d) (hp : d.stacks 1 = w.payload.reverse) :
    ∃ t e, Trace program t (d.withPC (some program.entry)) (e.withPC none) ∧
      t ≤ cost cap axis w (max (d.stacks 7).length (d.stacks 8).length)+1 ∧
      termStep (toNat cap) axis (totals d) w.payload = some (totals e) ∧
      ready cap axis e ∧ e.stacks 1 = [] ∧ e.stacks 0 = d.stacks 0 ∧
      (∀ i : Fin 16, i ∈ ([13,14,15] : List (Fin 16)) → e.regs i = d.regs i) := by
  obtain ⟨t,e,he,ht,hv,hready,hp0,hs,hrg⟩ := command_eval cap axis w d hr hp
  exact ⟨t+1,e,compiled_halt_trace he 0 0,by omega,hv,hready,hp0,hs,hrg⟩

#print axioms program_execution
#print axioms select_exact
#print axioms push_exact
#print axioms command_eval
end GIR.Complexity.TermMachine
