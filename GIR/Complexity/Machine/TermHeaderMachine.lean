import GIR.Complexity.Representation.TermRecords
import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! Fixed parser for the sign and magnitude of a well-formed term record.
The outer reader supplies the reversed payload. No ownership decision or
coefficient decoding is assumed. -/
namespace GIR.Complexity.Machine.TermHeaderMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := StructuredProgram.State 16 12
abbrev Code := Cmd 16 12

def headerPorts : RecordPrograms.Ports 16 12 where
  tag := 0
  present := 1
  found := 2
  source := 2
  payload := 3
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

-- Stack 1 is the outer reversed payload; 2 is the forward coordinate stream;
-- 3 is the reversed magnitude scratch; 4 is the forward magnitude.
-- Register 12 retains the sign. Registers 13,14,15 and stack 0 are framed.
def forwardPayload : Code := .call (StackRoutines.transferProgram 1 2 0 1)
def readSign : Code := RecordPrograms.atom (.pop 2 12 1)
def readMagnitude : Code := RecordPrograms.reader headerPorts
def forwardMagnitude : Code := .call (StackRoutines.transferProgram 3 4 0 1)
def command : Code := .seq forwardPayload (.seq readSign (.seq readMagnitude forwardMagnitude))

theorem command_eval (w : TermWords) (d : Data)
    (hp : d.stacks 1 = w.payload.reverse) (h2 : d.stacks 2 = [])
    (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) :
    ∃ e : Data, Eval command (3*w.payload.length+9*w.magnitude.length+11) d e ∧
      e.regs 12 = w.negative ∧ e.stacks 1 = [] ∧
      e.stacks 2 = ProgramEncoding.encodeRecords w.coordinates ∧
      e.stacks 3 = [] ∧ e.stacks 4 = w.magnitude ∧
      (∀ i : Fin 12, i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 16, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 12 → e.regs i = d.regs i) := by
  let a : Data := ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks 1 2 d.stacks⟩
  have ha : Eval forwardPayload (3*w.payload.length+3) d a := by
    have h := ListRegisterProgram.transfer_run (r := 16) (s := 12) 1 2 0 1
      (by decide) (by decide) d.regs d.stacks
    rw [hp,List.length_reverse] at h
    exact .call _ h
  have ha2 : a.stacks 2 = w.payload := by
    simp [a,StackRoutines.transferStacks,hp,h2]
  let b := (StructuredProgram.Atom.pop (2 : Fin 12) (12 : Fin 16) 1).eval a
  have hb : Eval readSign 1 a b := .base (.atom _ _)
  have hb2 : b.stacks 2 = Encoding.frame w.magnitude ++ ProgramEncoding.encodeRecords w.coordinates := by
    simp [b,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,ha2,TermWords.payload]
  have hb3 : b.stacks 3 = [] := by
    simp [b,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,a,StackRoutines.transferStacks,h3]
  have hbSign : b.regs 12 = w.negative := by
    simp [b,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,readRegs,ha2,TermWords.payload]
  have hstart : RecordPrograms.state headerPorts b (b.regs 0) (b.regs 1) (b.regs 2)
      (Encoding.frame w.magnitude ++ ProgramEncoding.encodeRecords w.coordinates) [] = b := by
    apply RecordPrograms.state_eq_self <;> first | rfl | exact hb2 | exact hb3
  let c := RecordPrograms.state headerPorts b false true (b.regs 2)
    (ProgramEncoding.encodeRecords w.coordinates) w.magnitude.reverse
  have hc := RecordPrograms.reader_eval headerPorts b w.magnitude
    (ProgramEncoding.encodeRecords w.coordinates) [] (b.regs 0) (b.regs 1) (b.regs 2)
  rw [hstart,List.append_nil] at hc
  have hc3 : c.stacks 3 = w.magnitude.reverse := by simp [c,headerPorts,RecordPrograms.state]
  have hc4 : c.stacks 4 = [] := by
    simp [c,headerPorts,RecordPrograms.state,b,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,a,StackRoutines.transferStacks,h4]
  let e : Data := ⟨readRegs c.regs 0 1 none, StackRoutines.transferStacks 3 4 c.stacks⟩
  have he : Eval forwardMagnitude (3*w.magnitude.length+3) c e := by
    have h := ListRegisterProgram.transfer_run (r := 16) (s := 12) 3 4 0 1
      (by decide) (by decide) c.regs c.stacks
    rw [hc3,List.length_reverse] at h
    exact .call _ h
  refine ⟨e,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hcost : (3*w.payload.length+3)+(1+((6*w.magnitude.length+4)+(3*w.magnitude.length+3))) = 3*w.payload.length+9*w.magnitude.length+11 := by omega
    rw [← hcost]
    exact ha.seq (hb.seq (hc.seq he))
  · simp [e,readRegs,c,RecordPrograms.state,headerPorts,hbSign]
  · simp [e,StackRoutines.transferStacks,c,RecordPrograms.state,headerPorts,b,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,a]
  · simp [e,StackRoutines.transferStacks,c,RecordPrograms.state,headerPorts]
  · simp [e,StackRoutines.transferStacks]
  · simp [e,StackRoutines.transferStacks,hc3,hc4]
  · intro i hi1 hi2 hi3 hi4
    simp [e,StackRoutines.transferStacks,c,RecordPrograms.state,headerPorts,b,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,a,hi1,hi2,hi3,hi4]
  · intro i hi0 hi1 hi2 hi12
    simp [e,readRegs,c,RecordPrograms.state,headerPorts,b,StructuredProgram.Atom.eval,StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,execInstr,a,hi0,hi1,hi2,hi12]

#print axioms command_eval
end GIR.Complexity.Machine.TermHeaderMachine
