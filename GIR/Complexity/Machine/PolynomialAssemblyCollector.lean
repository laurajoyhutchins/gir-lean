import GIR.Complexity.Machine.PolynomialAssemblyFold

/-! Direct handoff from a reverse-cons polynomial collector to the
ordered arithmetic fold. The record reversal and fold share the physical
source port; neither a semantic reserialization nor an uncharged host
reorder occurs. A caller supplies the initial accumulator and width. -/
namespace GIR.Complexity.PolynomialAssembly.Fold
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open SubexpNormalizeProgram (filterState reverseRecordsCmd)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev CollectorData := StructuredProgram.State 80 60
abbrev CollectorCode := Cmd 80 60
def foldRegs : Fin 77 → Fin 80 := Fin.castAdd 3
def foldStacks : Fin 58 → Fin 60 := Fin.castAdd 2
def orderRegs : Fin 3 → Fin 80 := ![77,78,79]
def orderStacks : Fin 4 → Fin 60 := ![58,59,55,56]
theorem foldRegs_inj : Function.Injective foldRegs := Fin.castAdd_injective 77 3
theorem foldStacks_inj : Function.Injective foldStacks := Fin.castAdd_injective 58 2
theorem orderRegs_inj : Function.Injective orderRegs := by decide
theorem orderStacks_inj : Function.Injective orderStacks := by decide

def collectorView (a : CollectorData) : Data := projectState foldRegs foldStacks a
def restoreCollector : CollectorCode := liftCommand reverseRecordsCmd 0 2 orderRegs orderStacks
def collectorCommand (mode : Bool) : CollectorCode :=
  .seq restoreCollector (liftCommand (command mode) 55 0 foldRegs foldStacks)

/-- Exact composition from the serialized reverse collector to the
fold output. Both phases execute in a single fixed machine. The caller
can alias the producer's output port with stack 58 via liftCommand. -/
theorem collectorCommand_eval (mode : Bool) (H W C D E B : Nat)
    (items : List Poly) (initial : Poly) (cost : Poly → Nat)
    (hadm : ∀ pre q rest, items = pre++q::rest →
      admitted mode H W C D E B (pre.foldl (step mode) initial) q ∧
      visitCost mode H W C D E B (pre.foldl (step mode) initial) q ≤ cost q)
    (a : CollectorData) (hready : ready W (collectorView a) initial)
    (hrev : a.stacks 58 = encodeRecords (items.map word).reverse)
    (h55 : a.stacks 55 = encodeRecords []) (h56 : a.stacks 56 = [])
    (h59 : a.stacks 59 = []) :
    ∃ n b, Eval (collectorCommand mode) n a b ∧
      n ≤ 10*(encodeRecords (items.map word)).length+5+
        MeasuredPolynomialFold.budget word cost items ∧
      b.stacks 0 = word (items.foldl (step mode) initial) ∧
      b.stacks 52 = List.replicate W true ∧
      b.stacks 58 = [] := by
  let records := items.map word
  let z := filterState false true false [] [] (encodeRecords records) []
  let c := embedState orderRegs orderStacks a z
  have hs : projectState orderRegs orderStacks a =
      filterState (a.regs 77) (a.regs 78) (a.regs 79)
        (encodeRecords records.reverse++[]) [] (encodeRecords []) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> first | exact h59 | exact h55 | exact h56 |
        (simpa only [List.append_nil] using hrev)
  obtain ⟨u,hu,hc⟩ := ArchiveTransfer.restoreRecords_eval orderRegs orderStacks
    orderRegs_inj orderStacks_inj a records [] [] (a.regs 77) (a.regs 78) (a.regs 79) hs
  have hframe (i : Fin 58) (h55 : i ≠ 55) (h56 : i ≠ 56) :
      (collectorView c).stacks i = (collectorView a).stacks i := by
    change c.stacks (foldStacks i) = a.stacks (foldStacks i)
    apply embedState_stack_frame orderRegs orderStacks a z (foldStacks i)
    rintro ⟨j,hj⟩
    have hh := congrArg (fun i : Fin 60 => i.val) hj
    have hi := i.isLt
    fin_cases j <;> simp [orderStacks,foldStacks] at hh
    · omega
    · omega
    · exact h55 (Fin.ext hh.symm)
    · exact h56 (Fin.ext hh.symm)
  have hr : ready W (collectorView c) initial := by
    refine ⟨(hframe 0 (by decide) (by decide)).trans hready.1,
      (hframe 52 (by decide) (by decide)).trans hready.2.1,
      (hframe 57 (by decide) (by decide)).trans hready.2.2.1,?_⟩
    intro i hi
    have hl := ((scratch_mem i).mp hi).1
    have h55 : i ≠ 55 := by intro h; subst i; omega
    have h56 : i ≠ 56 := by intro h; subst i; omega
    exact (hframe i h55 h56).trans (hready.2.2.2 i hi)
  let d := collectorView c
  have hc55 : d.stacks 55 = encodeRecords records :=
    embedState_stack orderRegs orderStacks a z orderStacks_inj 2
  have hc56 : d.stacks 56 = [] :=
    embedState_stack orderRegs orderStacks a z orderStacks_inj 3
  have hself := RecordPrograms.state_eq_self outer d (d.regs 74) (d.regs 75)
    (d.regs 76) (encodeRecords records++[]) [] rfl rfl rfl
    (by simpa using hc55) hc56
  obtain ⟨t,next,ht,hnext,he⟩ := command_eval mode H W C D E B items initial
    cost hadm d hr [] (d.regs 74) (d.regs 75) (d.regs 76)
  rw [hself] at he
  let out := RecordPrograms.state outer next false true false [] []
  let b := embedState foldRegs foldStacks c out
  have hb := eval_liftCommand_from_state (command mode) 55 0
    foldRegs foldStacks c foldRegs_inj foldStacks_inj he
  refine ⟨_,b,hc.seq hb,by omega,?_,?_,?_⟩
  · exact (embedState_stack foldRegs foldStacks c out foldStacks_inj 0).trans
      ((RecordPrograms.state_stack_frame outer next false true false [] [] 0
        (by decide) (by decide)).trans hnext.1)
  · exact (embedState_stack foldRegs foldStacks c out foldStacks_inj 52).trans
      ((RecordPrograms.state_stack_frame outer next false true false [] [] 52
        (by decide) (by decide)).trans hnext.2.1)
  · have hkeep := embedState_stack_frame foldRegs foldStacks c out 58 (by
      rintro ⟨i,hi⟩
      have h := congrArg (fun j : Fin 60 => j.val) hi
      have hil := i.isLt
      change i.val = 58 at h
      omega)
    exact hkeep.trans (embedState_stack orderRegs orderStacks a z orderStacks_inj 0)

#print axioms collectorCommand_eval
end GIR.Complexity.PolynomialAssembly.Fold
