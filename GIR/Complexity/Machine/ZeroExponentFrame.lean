import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.CountModel

/-! Produce the framed zero exponent vector from an actual unary width.
The width is consumed. The sign register and the third stack are retained.
The loop is the zero-coordinate portion of SignedUnitRecord, independent
of the magnitude of the coefficient. -/
namespace GIR.Complexity.ZeroExponentFrame
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
abbrev Data := StructuredProgram.State 4 3
abbrev Code := Cmd 4 3

def pushWord : List Bool → Code
  | [] => .base .skip
  | b::bs => .seq (pushWord bs) (.seq
      (RecordPrograms.atom (.set 2 b)) (RecordPrograms.atom (.push 1 2)))

theorem pushWord_eval (bs : List Bool) (d : Data) :
    ∃ e, Eval (pushWord bs) (2*bs.length) d e ∧
      e.stacks = Function.update d.stacks 1 (bs++d.stacks 1) ∧
      (∀ i : Fin 4, i ≠ 2 → e.regs i = d.regs i) := by
  induction bs generalizing d with
  | nil =>
    exact ⟨d,by simpa [pushWord] using (Eval.base (StructuredProgram.Eval.skip d)),by simp,by simp⟩
  | cons b bs ih =>
    obtain ⟨a,ha,hs,hr⟩ := ih d
    let x := (StructuredProgram.Atom.set (2 : Fin 4) b).eval a
    let e := (StructuredProgram.Atom.push (1 : Fin 3) (2 : Fin 4)).eval x
    have he : Eval (pushWord (b::bs)) (2*bs.length+2) d e :=
      ha.seq ((Eval.base (StructuredProgram.Eval.atom _ a)).seq
        (Eval.base (StructuredProgram.Eval.atom _ x)))
    refine ⟨e,by simpa [Nat.mul_succ] using he,?_,?_⟩
    · funext i
      by_cases hi : i = 1 <;>
        simp [e,x,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg,execInstr,hs,hi]
    · intro i hi
      simpa [e,x,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,hi] using hr i hi

def zeroRecord : List Bool := true :: Encoding.frame (binaryNat 0)
def popWidth : Code := RecordPrograms.atom (.pop 0 0 1)
def body : Code := .seq (pushWord zeroRecord) popWidth
def loop : Code := .while 1 body

theorem popWidth_eval (d : Data) (n : Nat)
    (h : d.stacks 0 = List.replicate n true) :
    ∃ e, Eval popWidth 1 d e ∧ e.stacks 0 = List.replicate (n-1) true ∧
      e.regs 1 = decide (0<n) ∧ e.stacks 1 = d.stacks 1 ∧
      e.stacks 2 = d.stacks 2 ∧ e.regs 3 = d.regs 3 := by
  let e := (StructuredProgram.Atom.pop (0 : Fin 3) (0 : Fin 4) 1).eval d
  refine ⟨e,.base (.atom _ _),?_,?_,?_,?_,?_⟩ <;>
    cases n <;> simp [e,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,h,List.replicate_succ]

theorem loop_eval (n k : Nat) (d : Data)
    (h0 : d.stacks 0 = List.replicate (n-1) true)
    (hg : d.regs 1 = decide (0<n))
    (h1 : d.stacks 1 = encodeRecords (List.replicate k (binaryNat 0))) :
    ∃ e, Eval loop ((2*zeroRecord.length+2)*n+1) d e ∧
      e.stacks 0 = [] ∧
      e.stacks 1 = encodeRecords (List.replicate (k+n) (binaryNat 0)) ∧
      e.stacks 2 = d.stacks 2 ∧ e.regs 3 = d.regs 3 := by
  induction n generalizing k d with
  | zero =>
    exact ⟨d,by simpa [loop] using (Eval.while_false (body:=body) (a:=d) (test:=1) (by simpa using hg)),
      by simpa using h0,by simpa using h1,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,has,har⟩ := pushWord_eval zeroRecord d
    have ha0 : a.stacks 0 = List.replicate n true := by simpa [has] using h0
    obtain ⟨b,hb,hb0,hbg,hb1,hb2,hb3⟩ := popWidth_eval a n ha0
    have hbk : b.stacks 1 = encodeRecords (List.replicate (k+1) (binaryNat 0)) := by
      rw [hb1,has,Function.update_self,h1]
      rfl
    obtain ⟨e,he,he0,he1,he2,he3⟩ := ih (k+1) b hb0 hbg hbk
    have hguard : d.regs 1 = true := by simpa using hg
    refine ⟨e,?_,he0,?_,?_,?_⟩
    · rw [show (2*zeroRecord.length+2)*(n+1)+1 =
        (2*zeroRecord.length+1)+((2*zeroRecord.length+2)*n+1)+1 by rw [Nat.mul_succ]; omega]
      exact Eval.while_true hguard (ha.seq hb) he
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he1
    · rw [he2,hb2,has]; simp
    · exact he3.trans (hb3.trans (har 3 (by decide)))

def coordinates : Code := .seq popWidth loop

theorem coordinates_eval (W : Nat) (d : Data)
    (h0 : d.stacks 0 = List.replicate W true) (h1 : d.stacks 1 = [false]) :
    ∃ e, Eval coordinates ((2*zeroRecord.length+2)*W+2) d e ∧
      e.stacks 0 = [] ∧ e.stacks 1 = encodeRecords (List.replicate W (binaryNat 0)) ∧
      e.stacks 2 = d.stacks 2 ∧ e.regs 3 = d.regs 3 := by
  obtain ⟨a,ha,ha0,hag,ha1,ha2,ha3⟩ := popWidth_eval d W h0
  obtain ⟨e,he,he0,he1,he2,he3⟩ := loop_eval W 0 a ha0 hag (ha1.trans h1)
  refine ⟨e,?_,he0,by simpa using he1,he2.trans ha2,he3.trans ha3⟩
  rw [show (2*zeroRecord.length+2)*W+2 = 1+((2*zeroRecord.length+2)*W+1) by omega]
  exact ha.seq he

def command : Code := .seq (pushWord [false]) coordinates

theorem command_eval (W : Nat) (d : Data)
    (h0 : d.stacks 0 = List.replicate W true) (h1 : d.stacks 1 = []) :
    ∃ e, Eval command (10*W+4) d e ∧
      e.stacks 0 = [] ∧ e.stacks 1 = encodeRecords ((List.replicate W 0).map binaryNat) ∧
      e.stacks 2 = d.stacks 2 ∧ e.regs 3 = d.regs 3 := by
  obtain ⟨a,ha,has,har⟩ := pushWord_eval [false] d
  have ha0 : a.stacks 0 = List.replicate W true := by simp [has,h0]
  have ha1 : a.stacks 1 = [false] := by simp [has,h1]
  obtain ⟨b,hb,hb0,hb1,hb2,hb3⟩ := coordinates_eval W a ha0 ha1
  have hzero : zeroRecord.length = 4 := by decide
  have he : Eval command (2+((2*zeroRecord.length+2)*W+2)) d b := ha.seq hb
  rw [hzero,show 2+((2*4+2)*W+2) = 10*W+4 by omega] at he
  refine ⟨b,he,hb0,?_,?_,hb3.trans (har 3 (by decide))⟩
  · simpa [List.map_replicate] using hb1
  · rw [hb2,has]; simp

#print axioms pushWord_eval
#print axioms loop_eval
#print axioms coordinates_eval
#print axioms command_eval
end GIR.Complexity.ZeroExponentFrame
