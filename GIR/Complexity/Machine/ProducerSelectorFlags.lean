import GIR.Complexity.Machine.ProducerClusterWidth
import GIR.Complexity.Machine.ProducerCheckRowFrame

/-! Compare both selected block labels against the live binary color
query. Visit the right label before the left, so the existing measured
membership writer produces the forward flags expected by CheckRow.fields.
Neither active-side Boolean is supplied as input. The label words are
the output boundary of the physical coordinate extraction service. -/
namespace GIR.Complexity.ProducerSelectorFlags
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

abbrev Data := ProducerClusterWidth.Data
abbrev Code := ProducerClusterWidth.Code

def labels (left right : Nat) : List (List Bool) :=
  [binaryNat right,binaryNat left]

def clearCount : Code := .call (StackRoutines.clearProgram 6 0 1)
def command : Code := .seq ProducerClusterWidth.command clearCount

structure Ready (left right color : Nat) (d : Data) : Prop where
  source : d.stacks 0 = encodeRecords (labels left right)
  payload : d.stacks 1 = []
  query : ProducerClusterWidth.Invariant (binaryNat color) d
  flags : d.stacks 5 = []
  count : d.stacks 6 = []

/-- The same exact word equality used by cluster membership computes
both flags. The temporary unary match count is consumed by a measured
clear, while the binary query remains available for the next block. -/
theorem command_eval (left right color : Nat) (d : Data)
    (h : Ready left right color d) :
    ∃ t e, Eval command t d e ∧
      t ≤ 26*((binaryNat left).length+(binaryNat right).length)+
        40*(binaryNat color).length+74 ∧
      e.stacks 5 = [color == left,color == right] ∧
      e.stacks 0 = [] ∧ e.stacks 1 = [] ∧ e.stacks 6 = [] ∧
      ProducerClusterWidth.Invariant (binaryNat color) e := by
  obtain ⟨u,a,hu,ha,h0,h1,hq,hf,hc⟩ :=
    ProducerClusterWidth.command_eval (binaryNat color) (labels left right) [] d
      (by simpa using h.source) h.payload h.query
  let e : Data := ⟨readRegs a.regs 0 1 none,StackRoutines.clearStacks 6 a.stacks⟩
  have he : Eval clearCount (2*(a.stacks 6).length+3) a e :=
    .call _ (ListRegisterProgram.clear_run 6 0 1 a.regs a.stacks)
  have hf' : a.stacks 5 = [color == left,color == right] := by
    rw [hf,h.flags]
    simp only [labels,List.map_cons,List.map_nil,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.cons_append,List.append_nil,
      ProducerClusterWidth.binary_eq]
    congr 1 <;> simp [eq_comm]
  have hn : (a.stacks 6).length ≤ 2 := by
    rw [hc,h.count,List.append_nil,List.length_replicate]
    simp [labels,List.countP_cons]
    split <;> split <;> omega
  have hu' : u ≤ 26*((binaryNat left).length+(binaryNat right).length)+
      40*(binaryNat color).length+67 := by
    simp only [labels,RecordPrograms.budget] at hu
    omega
  refine ⟨_,e,ha.seq he,by omega,?_,?_,?_,?_,?_⟩
  · simpa [e,StackRoutines.clearStacks] using hf'
  · simpa [e,StackRoutines.clearStacks] using h0
  · simpa [e,StackRoutines.clearStacks] using h1
  · simp [e,StackRoutines.clearStacks]
  · rcases hq with ⟨hq2,hq3,hq4⟩
    exact ⟨by simpa [e,StackRoutines.clearStacks] using hq2,
      by simpa [e,StackRoutines.clearStacks] using hq3,
      by simpa [e,StackRoutines.clearStacks] using hq4⟩

/-- Empty blocks are not assigned a fictitious label. Their row flags
are two actual false writes, with no active-side comparison. -/
def emptyFlags : Code :=
  .seq (.base (.atom (.set 0 false)))
    (.seq (.base (.atom (.push 5 0))) (.base (.atom (.push 5 0))))

theorem emptyFlags_eval (d : Data) (h : d.stacks 5 = []) :
    ∃ e, Eval emptyFlags 3 d e ∧ e.stacks 5 = [false,false] ∧
      (∀ i, i ≠ 5 → e.stacks i = d.stacks i) := by
  let a := (StructuredProgram.Atom.set (0 : Fin 7) false).eval d
  let b := (StructuredProgram.Atom.push (5 : Fin 7) (0 : Fin 7)).eval a
  let e := (StructuredProgram.Atom.push (5 : Fin 7) (0 : Fin 7)).eval b
  have ha : Eval (.base (.atom (.set 0 false))) 1 d a := .base (.atom _ _)
  have hb : Eval (.base (.atom (.push 5 0))) 1 a b := .base (.atom _ _)
  have he : Eval (.base (.atom (.push 5 0))) 1 b e := .base (.atom _ _)
  refine ⟨e,ha.seq (hb.seq he),?_,?_⟩
  · simp [e,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,h]
  · intro i hi
    simp [e,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hi]

#print axioms command_eval
#print axioms emptyFlags_eval
end GIR.Complexity.ProducerSelectorFlags
