import GIR.Complexity.Machine.TermContributionMachine
import GIR.Complexity.Representation.OwnerRecords

/-! The runtime axis is represented by a countdown of axis+1 Boolean cells.
Its width is linear in the geographic dimension, not the ambient variable count.
One tick per visited coordinate detects the target exactly, even after exhaustion. -/
namespace GIR.Complexity.Machine.OwnerCursorMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open TermHeaderMachine (Data Code)

def tick : Code := .seq (RecordPrograms.atom (.pop 9 0 1))
  (.seq (RecordPrograms.atom (.peek 9 0 2))
    (.seq (RecordPrograms.atom (.bnot 2 2)) (RecordPrograms.atom (.band 11 1 2))))

theorem tick_eval (d : Data) :
    ∃ e : Data, Eval tick 4 d e ∧ e.stacks 9 = (d.stacks 9).tail ∧
      e.regs 11 = decide ((d.stacks 9).length = 1) ∧
      (∀ i : Fin 12, i ≠ 9 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 16, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 11 → e.regs i = d.regs i) := by
  let a := (StructuredProgram.Atom.pop (9 : Fin 12) (0 : Fin 16) 1).eval d
  let b := (StructuredProgram.Atom.peek (9 : Fin 12) (0 : Fin 16) 2).eval a
  let c := (StructuredProgram.Atom.bnot (s := 12) (2 : Fin 16) 2).eval b
  let e := (StructuredProgram.Atom.band (s := 12) (11 : Fin 16) 1 2).eval c
  refine ⟨e,?_,?_,?_,?_,?_⟩
  · exact Eval.seq (.base (.atom _ _)) (Eval.seq (.base (.atom _ _)) (Eval.seq (.base (.atom _ _)) (.base (.atom _ _))))
  · simp [e,c,b,a,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr]
  · cases h : d.stacks 9 with
    | nil => simp [e,c,b,a,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,readRegs,h]
    | cons x xs =>
      cases xs <;> simp [e,c,b,a,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,readRegs,h]
  · intro i hi
    simp [e,c,b,a,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,hi]
  · intro i h0 h1 h2 h11
    simp [e,c,b,a,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,readRegs,h0,h1,h2,h11]

def ports : RecordPrograms.Ports 16 12 where
  tag := 9
  present := 10
  found := 8
  source := 2
  payload := 3
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def regMap : Fin 11 → Fin 16 := Fin.castAdd 5
def stackMap : Fin 6 → Fin 12 := ![2,3,5,1,10,11]
theorem regMap_injective : Function.Injective regMap := Fin.castAdd_injective 11 5
theorem stackMap_injective : Function.Injective stackMap := by decide

def restrict (d : Data) : OwnerRecords.Data := ⟨d.regs ∘ regMap,d.stacks ∘ stackMap⟩
def invariant (cap : List Bool) (d : Data) : Prop := OwnerRecords.invariant cap (restrict d)

theorem restrict_state (d : Data) (v pr f : Bool) (src out : List Bool) :
    restrict (RecordPrograms.state ports d v pr f src out) =
      RecordPrograms.state OwnerRecords.ports (restrict d) v pr f src out := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    fin_cases i <;> simp [restrict,regMap,ports,OwnerRecords.ports,RecordPrograms.state,Function.comp_def]
  · funext i
    fin_cases i <;> simp [restrict,stackMap,ports,OwnerRecords.ports,RecordPrograms.state,Function.comp_def]

def compareProgram := compiled OwnerRecords.callback 0 0
def compare : Code := .call (ProgramLinking.liftProgram compareProgram regMap stackMap)
def callback : Code := .seq compare tick

def effect (_ : List Bool) (a b : Data) : Prop :=
  (b.stacks 9).length = (a.stacks 9).length-1 ∧
  b.regs 11 = decide ((a.stacks 9).length=1) ∧
  (∀ i : Fin 12, i ∈ ([0,4,6,7,8] : List (Fin 12)) → b.stacks i = a.stacks i) ∧
  (∀ i : Fin 16, i ∈ ([12,13,14,15] : List (Fin 16)) → b.regs i = a.regs i)

theorem callback_contract (cap : List Bool) :
    RecordPrograms.CallbackContractWith ports callback (OwnerRecords.low cap)
      (fun bits => OwnerRecords.callbackCost cap bits+5) (invariant cap) effect := by
  intro bits tail base hi
  let d := RecordPrograms.state ports base false true false tail bits.reverse
  obtain ⟨t,b,ht,hb,hcall⟩ := OwnerRecords.callback_contract cap bits tail (restrict base) hi
  let localOut := RecordPrograms.state OwnerRecords.ports b false true (OwnerRecords.low cap bits) tail []
  have hstart : restrict d = RecordPrograms.state OwnerRecords.ports (restrict base) false true false tail bits.reverse := restrict_state _ _ _ _ _ _
  have hself : embedState regMap stackMap d (restrict d) = d := by
    apply embedState_eq_of_ports regMap stackMap d d (restrict d) regMap_injective stackMap_injective <;> intros <;> rfl
  let a := embedState regMap stackMap d localOut
  have hc := eval_call_lifted compareProgram regMap stackMap d regMap_injective stackMap_injective
    (compiled_halt_trace hcall 0 0)
  change Eval compare (t+1) (embedState regMap stackMap d (RecordPrograms.state OwnerRecords.ports (restrict base) false true false tail bits.reverse)) a at hc
  rw [← hstart,hself] at hc
  have haLocal : restrict a = localOut := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      exact embedState_register regMap stackMap d localOut regMap_injective i
    · funext i
      exact embedState_stack regMap stackMap d localOut stackMap_injective i
  have haInv : invariant cap a := by
    unfold invariant
    rw [haLocal]
    simpa [localOut,OwnerRecords.invariant,OwnerRecords.ports,RecordPrograms.state] using hb
  have haCursor : a.stacks 9 = base.stacks 9 := by
    rw [show a.stacks 9 = d.stacks 9 from embedState_stack_frame regMap stackMap d localOut 9 (by decide)]
    simp [d,ports,RecordPrograms.state]
  obtain ⟨e,he,hcursor,htarget,hst,hreg⟩ := tick_eval a
  have heInv : invariant cap e := by
    unfold invariant OwnerRecords.invariant restrict at *
    change a.stacks 5 = cap ∧ a.stacks 1 = [] ∧ a.stacks 10 = [] ∧ a.stacks 11 = [] at haInv
    change e.stacks 5 = cap ∧ e.stacks 1 = [] ∧ e.stacks 10 = [] ∧ e.stacks 11 = []
    rwa [hst 5 (by decide), hst 1 (by decide), hst 10 (by decide), hst 11 (by decide)]
  have heTag : e.regs 9 = false := by
    rw [hreg 9 (by decide) (by decide) (by decide) (by decide)]
    exact (embedState_register regMap stackMap d localOut regMap_injective 9).trans (by simp [localOut,OwnerRecords.ports,RecordPrograms.state])
  have hePresent : e.regs 10 = true := by
    rw [hreg 10 (by decide) (by decide) (by decide) (by decide)]
    exact (embedState_register regMap stackMap d localOut regMap_injective 10).trans (by simp [localOut,OwnerRecords.ports,RecordPrograms.state])
  have heFound : e.regs 8 = OwnerRecords.low cap bits := by
    rw [hreg 8 (by decide) (by decide) (by decide) (by decide)]
    exact (embedState_register regMap stackMap d localOut regMap_injective 8).trans (by simp [localOut,OwnerRecords.ports,RecordPrograms.state])
  have heSource : e.stacks 2 = tail := by
    rw [hst 2 (by decide)]
    exact (embedState_stack regMap stackMap d localOut stackMap_injective 0).trans (by simp [localOut,OwnerRecords.ports,RecordPrograms.state])
  have hePayload : e.stacks 3 = [] := by
    rw [hst 3 (by decide)]
    exact (embedState_stack regMap stackMap d localOut stackMap_injective 1).trans (by simp [localOut,OwnerRecords.ports,RecordPrograms.state])
  have hout : RecordPrograms.state ports e false true (OwnerRecords.low cap bits) tail [] = e :=
    RecordPrograms.state_eq_self ports e false true _ tail [] heTag hePresent heFound heSource hePayload
  refine ⟨t+1+4,e,by change t+1+4 ≤ OwnerRecords.callbackCost cap bits+5; omega,heInv,?_,?_⟩
  · refine ⟨?_,?_,?_,?_⟩
    · rw [hcursor,haCursor,List.length_tail]
    · rw [htarget,haCursor]
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      all_goals rw [hst _ (by decide), show a.stacks _ = d.stacks _ from embedState_stack_frame regMap stackMap d localOut _ (by decide)]
      all_goals simp [d,ports,RecordPrograms.state]
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      all_goals rw [hreg _ (by decide) (by decide) (by decide) (by decide), show a.regs _ = d.regs _ from embedState_register_frame regMap stackMap d localOut _ (by decide)]
      all_goals simp [d,ports,RecordPrograms.state]
  · rw [hout]
    exact hc.seq he

theorem history_target {test : List Bool → Bool} {records : List (List Bool)} {a b : Data}
    (h : RecordPrograms.Visits test effect records a b) :
    (records.any test && b.regs 11) =
      (records.findIdx? test).any (fun j => j+1 == (a.stacks 9).length) := by
  induction h with
  | nil => rfl
  | @hit bits rest base next ht he =>
    simp [List.findIdx?_cons,ht,he.2.1,eq_comm]
    apply Bool.eq_iff_iff.mpr
    simp
  | @miss bits rest base middle next ht he hr ih =>
    simp only [List.any_cons,ht,Bool.false_or,List.findIdx?_cons,Bool.false_eq_true,ite_false]
    rw [ih]
    cases hidx : rest.findIdx? test with
    | none => rfl
    | some j =>
      simp only [Option.any_some,Option.map_some,he.1]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      omega

theorem history_frame {test : List Bool → Bool} {records : List (List Bool)} {a b : Data}
    (h : RecordPrograms.Visits test effect records a b) :
    (∀ i : Fin 12, i ∈ ([0,4,6,7,8] : List (Fin 12)) → b.stacks i = a.stacks i) ∧
    (∀ i : Fin 16, i ∈ ([12,13,14,15] : List (Fin 16)) → b.regs i = a.regs i) := by
  induction h with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | hit _ he => exact he.2.2
  | miss _ he _ ih => exact ⟨fun i hi => (ih.1 i hi).trans (he.2.2.1 i hi),
      fun i hi => (ih.2 i hi).trans (he.2.2.2 i hi)⟩

theorem history_cursor_le {test : List Bool → Bool} {records : List (List Bool)} {a b : Data}
    (h : RecordPrograms.Visits test effect records a b) : (b.stacks 9).length ≤ (a.stacks 9).length := by
  induction h with
  | nil => exact le_rfl
  | hit _ he => have := he.1; omega
  | miss _ he _ ih => have := he.1; omega

theorem unread_le (test : List Bool → Bool) (records : List (List Bool)) :
    (RecordPrograms.unread test records []).length ≤ (ProgramEncoding.encodeRecords records).length := by
  induction records with
  | nil => simp [RecordPrograms.unread]
  | cons x xs ih =>
    change (RecordPrograms.unread test xs []).length ≤ (Encoding.encodeList id xs).length at ih
    change (RecordPrograms.unread test (x::xs) []).length ≤ (Encoding.encodeList id (x::xs)).length
    rw [RecordPrograms.unread,Encoding.length_encodeList_cons]
    split <;> simp_all <;> omega

def copyAxis : Code := .call (StackRoutines.copyProgram 6 9 11 0 1)
def scan : Code := RecordPrograms.iterate ports callback
def markSelected : Code := RecordPrograms.atom (.band 11 8 11)
def clearCoords : Code := .call (StackRoutines.clearProgram 2 0 1)
def clearCursor : Code := .call (StackRoutines.clearProgram 9 0 1)
def command : Code := .seq copyAxis (.seq scan (.seq markSelected (.seq clearCoords clearCursor)))

open ProgramEncoding

/-- Full ownership scan on an unsplit coordinate record list. Stack 6 is the
preserved runtime axis word of length axis+1. Early termination and cleanup
are charged; the input does not carry any precomputed ownership flag. -/
theorem command_eval (cap : List Bool) (axis : Nat) (records : List (List Bool)) (d : Data)
    (hi : invariant cap d) (haxis : (d.stacks 6).length = axis+1)
    (hsrc : d.stacks 2 = encodeRecords records) (hp : d.stacks 3 = [])
    (hclean : d.stacks 9 = []) :
    ∃ t e, Eval command t d e ∧
      t ≤ (17*cap.length+52)*((encodeRecords records).length+1)+9*(axis+1)+12 ∧
      e.regs 11 = decide (records.findIdx? (OwnerRecords.low cap) = some axis) ∧
      invariant cap e ∧ e.stacks 2 = [] ∧ e.stacks 3 = [] ∧ e.stacks 9 = [] ∧
      (∀ i : Fin 12, i ∈ ([0,4,6,7,8] : List (Fin 12)) → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 16, i ∈ ([12,13,14,15] : List (Fin 16)) → e.regs i = d.regs i) := by
  have hi' : d.stacks 5 = cap ∧ d.stacks 1 = [] ∧ d.stacks 10 = [] ∧ d.stacks 11 = [] := hi
  let a : Data := ⟨readRegs d.regs 0 1 none,StackRoutines.copyStacks 6 9 d.stacks⟩
  have ha : Eval copyAxis (7*(axis+1)+5) d a := by
    have h := ListRegisterProgram.copy_run (r := 16) (s := 12) 6 9 11 0 1
      (by decide) (by decide) (by decide) (by decide) d.regs d.stacks hi'.2.2.2
    rw [haxis] at h
    exact .call _ h
  have haInv : invariant cap a := by
    change a.stacks 5 = cap ∧ a.stacks 1 = [] ∧ a.stacks 10 = [] ∧ a.stacks 11 = []
    simpa [a,StackRoutines.copyStacks] using hi'
  have haAxis : (a.stacks 9).length = axis+1 := by simp [a,StackRoutines.copyStacks,hclean,haxis]
  have haSrc : a.stacks 2 = encodeRecords records := by simp [a,StackRoutines.copyStacks,hsrc]
  have haPayload : a.stacks 3 = [] := by simp [a,StackRoutines.copyStacks,hp]
  have hself : RecordPrograms.state ports a (a.regs 9) (a.regs 10) (a.regs 8) (encodeRecords records) [] = a := by
    apply RecordPrograms.state_eq_self <;> first | rfl | exact haSrc | exact haPayload
  obtain ⟨ts,next,ht,hn,hvis,hs⟩ := RecordPrograms.iterate_run_with ports callback
    (OwnerRecords.low cap) (fun bits => OwnerRecords.callbackCost cap bits+5) (invariant cap) effect
    (callback_contract cap) records [] a haInv (a.regs 9) (a.regs 10) (a.regs 8)
  rw [List.append_nil] at hs
  change Eval scan ts (RecordPrograms.state ports a (a.regs 9) (a.regs 10) (a.regs 8) (encodeRecords records) []) _ at hs
  rw [hself] at hs
  let b := RecordPrograms.state ports next false true (records.any (OwnerRecords.low cap))
    (RecordPrograms.unread (OwnerRecords.low cap) records []) []
  have hbInv : invariant cap b := by
    change b.stacks 5 = cap ∧ b.stacks 1 = [] ∧ b.stacks 10 = [] ∧ b.stacks 11 = []
    have hn' : next.stacks 5 = cap ∧ next.stacks 1 = [] ∧ next.stacks 10 = [] ∧ next.stacks 11 = [] := hn
    simpa [b,ports,RecordPrograms.state] using hn'
  have hbTarget : (b.regs 8 && b.regs 11) = decide (records.findIdx? (OwnerRecords.low cap) = some axis) := by
    have hh := history_target hvis
    rw [haAxis] at hh
    change (records.any (OwnerRecords.low cap) && next.regs 11) = _
    rw [hh]
    cases hidx : records.findIdx? (OwnerRecords.low cap) with
    | none => rfl
    | some j => simp only [Option.any_some]; apply Bool.eq_iff_iff.mpr; simp
  let c := (StructuredProgram.Atom.band (s := 12) (11 : Fin 16) 8 11).eval b
  have hc : Eval markSelected 1 b c := .base (.atom _ _)
  let f : Data := ⟨readRegs c.regs 0 1 none,StackRoutines.clearStacks 2 c.stacks⟩
  have hf : Eval clearCoords (2*(c.stacks 2).length+3) c f := .call _ (ListRegisterProgram.clear_run 2 0 1 c.regs c.stacks)
  let e : Data := ⟨readRegs f.regs 0 1 none,StackRoutines.clearStacks 9 f.stacks⟩
  have he : Eval clearCursor (2*(f.stacks 9).length+3) f e := .call _ (ListRegisterProgram.clear_run 9 0 1 f.regs f.stacks)
  have hst := RecordPrograms.program_budget_le_input (fun bits => OwnerRecords.callbackCost cap bits+5) records 13
    (17*cap.length+20) (by intro bits hb; unfold OwnerRecords.callbackCost; omega)
  have hunread := unread_le (OwnerRecords.low cap) records
  have hcoord : (c.stacks 2).length ≤ (encodeRecords records).length := by
    simpa [c,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,b,ports,RecordPrograms.state] using hunread
  have hcursorLen := history_cursor_le hvis
  have hcursor : (f.stacks 9).length ≤ axis+1 := by
    rw [haAxis] at hcursorLen
    simpa [f,StackRoutines.clearStacks,c,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,b,ports,RecordPrograms.state] using hcursorLen
  have hfr := history_frame hvis
  refine ⟨_,e,ha.seq (hs.seq (hc.seq (hf.seq he))),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hh : 13+(17*cap.length+20)+17 = 17*cap.length+50 := by omega
    rw [hh] at hst
    have hz : 2*((encodeRecords records).length+1) + (17*cap.length+50)*((encodeRecords records).length+1) =
        (17*cap.length+52)*((encodeRecords records).length+1) := by ring
    omega
  · simpa [e,f,c,readRegs,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr] using hbTarget
  · change e.stacks 5 = cap ∧ e.stacks 1 = [] ∧ e.stacks 10 = [] ∧ e.stacks 11 = []
    have hb' : b.stacks 5 = cap ∧ b.stacks 1 = [] ∧ b.stacks 10 = [] ∧ b.stacks 11 = [] := hbInv
    simpa [e,f,c,StackRoutines.clearStacks,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr] using hb'
  · simp [e,f,StackRoutines.clearStacks]
  · simp [e,f,c,StackRoutines.clearStacks,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,b,ports,RecordPrograms.state]
  · simp [e,StackRoutines.clearStacks]
  · intro i hi
    have hh := hfr.1 i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [e,f,c,StackRoutines.clearStacks,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,b,ports,RecordPrograms.state,a,StackRoutines.copyStacks]
  · intro i hi
    have hh := hfr.2 i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp_all [e,f,c,readRegs,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,b,ports,RecordPrograms.state,a]

#print axioms command_eval
#print axioms history_frame
#print axioms history_target
#print axioms tick_eval
#print axioms callback_contract
end GIR.Complexity.Machine.OwnerCursorMachine
