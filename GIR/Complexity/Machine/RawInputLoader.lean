import GIR.Complexity.Machine.RegisterDFSCore
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCountProgram
import OAI.Algorithms.SubexponentialSAT.ParserProgram
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! Physical external input loader, independent of semantic DFS traversal. -/
namespace GIR.Complexity.ScheduledDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open GIR.Complexity.RegisterDFS (BoundedEval)

private abbrev Data := RegisterDFS.Data 80
private abbrev Code := RegisterDFS.Code 80
private def registers (r : Nat) (hr : r ≤ 80) : Fin r ↪ Fin 80 := Fin.castLEEmb hr

/-- External raw input uses the existing unary dimension header followed
by the ordered clause-list body. No separate normalized encoding is
needed at the external boundary. -/
def rawInputWord {n : Nat} (F : RawCNF n) : List Bool :=
  Encoding.encodeNat n ++ SparseCountProgram.encodeBody F

def copyInput : Code :=
  .call (StackRoutines.copyProgram 256 265 0 0 1)

def seedHeader : Code :=
  .base (.seq (.atom (.set 0 false)) (.atom (.push 258 0)))

def headerStack : Fin 2 ↪ Fin 1220 where
  toFun := ![265,258]
  inj' := by decide

def parseHeader : Code :=
  .call (ProgramLinking.liftProgram ParserProgram.natProgram
    (registers 2 (by decide)) headerStack)

def loadInput : Code := .seq copyInput (.seq seedHeader parseHeader)

/-- The original word stays on stack 256. A charged copy followed by
the existing unary parser produces the exact raw body and the existing
DFS unary header, including its terminating false bit. All other
stacks, including any previously empty workspace, are preserved. -/
theorem loadInput_execution {n : Nat} (F : RawCNF n) (d : Data)
    (hsource : d.stacks 256 = rawInputWord F)
    (htmp : d.stacks 0 = [])
    (hbody : d.stacks 265 = [])
    (hheader : d.stacks 258 = []) :
    ∃ e, BoundedEval loadInput
      (7 * (rawInputWord F).length + 4 * n + 11) d e
      (stackBits d.stacks + 7 * (rawInputWord F).length + 4 * n + 11) ∧
      e.stacks 265 = SparseCountProgram.encodeBody F ∧
      e.stacks 258 = Encoding.encodeNat n ∧
      (∀ i, i ≠ 265 → i ≠ 258 → e.stacks i = d.stacks i) := by
  let a : Data :=
    ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 256 265 d.stacks⟩
  have hcopy : Eval copyInput (7 * (d.stacks 256).length + 5) d a :=
    Eval.call _ (ListRegisterProgram.copy_run 256 265 0 0 1
      (by decide) (by decide) (by decide) (by decide) d.regs d.stacks htmp)
  have habody : a.stacks 265 = rawInputWord F := by
    change StackRoutines.copyStacks 256 265 d.stacks 265 = _
    rw [StackRoutines.copyStacks_dst, hsource, hbody, List.append_nil]
  have haframe (i : Fin 1220) (hi : i ≠ 265) : a.stacks i = d.stacks i :=
    StackRoutines.copyStacks_frame 256 265 i d.stacks hi
  let q : Data :=
    ⟨Function.update a.regs 0 false, Function.update a.stacks 258 [false]⟩
  have hseed : Eval seedHeader 2 a q := by
    have hempty : a.stacks 258 = [] := (haframe 258 (by decide)).trans hheader
    have h := (StructuredProgram.Eval.atom (.set (0 : Fin 80) false) a).seq
      (StructuredProgram.Eval.atom (.push (258 : Fin 1220) (0 : Fin 80)) _)
    simpa [seedHeader, q, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr, hempty]
      using Eval.base h
  have hqbody : q.stacks 265 = rawInputWord F := by
    change Function.update a.stacks 258 [false] 265 = _
    rw [Function.update_of_ne (by decide : (265 : Fin 1220) ≠ 258)]
    exact habody
  have hqheader : q.stacks 258 = [false] := by
    change Function.update a.stacks 258 [false] 258 = _
    exact Function.update_self _ _ _
  let reg := registers 2 (by decide)
  let p : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair (q.regs 0) (q.regs 1),
      ParserProgram.pair (rawInputWord F) [false]⟩
  let b : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair false true,
      ParserProgram.pair (SparseCountProgram.encodeBody F) (Encoding.encodeNat n)⟩
  have hproj : projectState reg headerStack q = p := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i
      · exact hqbody
      · exact hqheader
  have htrace := ParserProgram.nat_trace n (SparseCountProgram.encodeBody F) [false]
    (q.regs 0) (q.regs 1)
  change Trace ParserProgram.natProgram (4*n+4)
    (p.withPC (some ParserProgram.natProgram.entry)) (b.withPC none) at htrace
  rw [← hproj] at htrace
  let e := embedState reg headerStack q b
  have hparse : Eval parseHeader (4*n+4) q e :=
    eval_call_from_state ParserProgram.natProgram reg headerStack q
      reg.injective headerStack.injective htrace
  have hwhole : Eval loadInput (7 * (rawInputWord F).length + 4*n + 11) d e := by
    have h := hcopy.seq (hseed.seq hparse)
    rw [hsource] at h
    have ht : 7 * (rawInputWord F).length + 4 * n + 11 =
        7 * (rawInputWord F).length + 5 + (2 + (4 * n + 4)) := by omega
    rw [ht]
    exact h
  refine ⟨e, ⟨hwhole, ?_⟩, ?_, ?_, ?_⟩
  · intro t c ht hc i
    have hbits := trace_dataBits (compiled loadInput 256 256) hc
    have hi : (c.stacks i).length ≤ stackBits c.stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((c.stacks j).length))
        (Finset.mem_univ i)
    change stackBits c.stacks ≤ stackBits d.stacks + t at hbits
    have hh := hi.trans hbits
    omega
  · exact embedState_stack reg headerStack q b headerStack.injective 0
  · exact embedState_stack reg headerStack q b headerStack.injective 1
  · intro i hc hh
    have hi : ¬ ∃ j, headerStack j = i := by
      rintro ⟨j, rfl⟩
      fin_cases j
      · exact hc rfl
      · exact hh rfl
    rw [embedState_stack_frame reg headerStack q b i hi]
    change Function.update a.stacks 258 [false] i = _
    rw [Function.update_of_ne hh]
    exact haframe i hc

#print axioms loadInput_execution

end GIR.Complexity.ScheduledDFS
