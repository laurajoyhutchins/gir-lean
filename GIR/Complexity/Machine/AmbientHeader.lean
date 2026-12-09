import GIR.Complexity.Machine.RegisterDFSCore
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram
import OAI.Algorithms.SubexponentialSAT.CounterPrograms

/-! Recover the runtime ambient dimension from the retained unary DFS
header. The existing finite length counter supplies the binary word.
No value-dependent program or proof-only binary encoding is introduced. -/
namespace GIR.Complexity.AmbientHeader
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open GIR.Complexity.RegisterDFS (BoundedEval)

private abbrev Data := RegisterDFS.Data 80
private abbrev Code := RegisterDFS.Code 80
private def registers (r : Nat) (hr : r ≤ 80) : Fin r ↪ Fin 80 := Fin.castLEEmb hr

def copyHeader : Code := .call (StackRoutines.copyProgram 258 0 1 0 1)

private def popHeader : StructuredProgram.Atom 80 1220 := .pop 0 0 1
private def reset0 : StructuredProgram.Atom 80 1220 := .set 0 false
private def reset1 : StructuredProgram.Atom 80 1220 := .set 1 false
private def reset2 : StructuredProgram.Atom 80 1220 := .set 2 false

def stripHeader : Code :=
  .base (.seq (.atom popHeader)
    (.seq (.atom reset0) (.seq (.atom reset1) (.atom reset2))))

def counterStack : Fin 3 ↪ Fin 1220 where
  toFun := ![0,267,1]
  inj' := by decide

def countHeader : Code :=
  .call (ProgramLinking.liftProgram CounterPrograms.lengthProgram
    (registers 3 (by decide)) counterStack)

def command : Code := .seq copyHeader (.seq stripHeader countHeader)

def timeBound (n : Nat) : Nat := n*(8*n+10)+7*(n+1)+12

/-- The one removed bit is charged and leaves exactly n bits, even for
n=0. The length counter counts bits, not true values, so the remaining
terminator does not change the result. The original unary word is
preserved for the DFS; only scratch and the binary ambient port change. -/
theorem execution (n : Nat) (d : Data)
    (hheader : d.stacks 258 = Encoding.encodeNat n)
    (h0 : d.stacks 0 = []) (h1 : d.stacks 1 = [])
    (hambient : d.stacks 267 = []) :
    ∃ t e w, t ≤ timeBound n ∧
      BoundedEval command t d e (stackBits d.stacks + timeBound n) ∧
      e.stacks 267 = w ∧ BinaryArithmetic.toNat w = n ∧ w.length ≤ n ∧
      e.stacks 0 = [] ∧ e.stacks 1 = [] ∧
      (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 267 → e.stacks i = d.stacks i) := by
  let a : Data :=
    ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 258 0 d.stacks⟩
  have hcopy : Eval copyHeader (7*(d.stacks 258).length+5) d a :=
    Eval.call _ (ListRegisterProgram.copy_run 258 0 1 0 1
      (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h1)
  have ha0 : a.stacks 0 = Encoding.encodeNat n := by
    change StackRoutines.copyStacks 258 0 d.stacks 0 = _
    rw [StackRoutines.copyStacks_dst, hheader, h0, List.append_nil]
  have haframe (i : Fin 1220) (hi : i ≠ 0) : a.stacks i = d.stacks i :=
    StackRoutines.copyStacks_frame 258 0 i d.stacks hi
  let q := reset2.eval (reset1.eval (reset0.eval (popHeader.eval a)))
  have hstrip : Eval stripHeader 4 a q :=
    Eval.base ((StructuredProgram.Eval.atom popHeader a).seq
      ((StructuredProgram.Eval.atom reset0 _).seq
        ((StructuredProgram.Eval.atom reset1 _).seq
          (StructuredProgram.Eval.atom reset2 _))))
  have hqstack (i : Fin 1220) :
      q.stacks i = Function.update a.stacks 0 (a.stacks 0).tail i := by
    rfl
  have hqframe (i : Fin 1220) (hi : i ≠ 0) : q.stacks i = d.stacks i := by
    rw [hqstack, Function.update_of_ne hi]
    exact haframe i hi
  let word := (Encoding.encodeNat n).tail
  have hword : word.length = n := by
    simp [word, Encoding.encodeNat, List.length_tail]
  have hq0 : q.stacks 0 = word := by
    rw [hqstack, Function.update_self, ha0]
  let reg := registers 3 (by decide)
  have hproject : (projectState reg counterStack q).withPC
      (some CounterPrograms.lengthProgram.entry) =
      initial CounterPrograms.lengthProgram word := by
    apply congrArg₂ (fun rs ss => Cfg.mk (some CounterPrograms.lengthProgram.entry) rs ss)
    · funext i
      fin_cases i <;>
        simp [q, reset0, reset1, reset2, popHeader, projectState, reg, registers,
          StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
          StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr]
    · funext i
      fin_cases i
      · exact hq0
      · exact (hqframe 267 (by decide)).trans hambient
      · exact (hqframe 1 (by decide)).trans h1
  obtain ⟨w, hw, hlen, tc, htc, ht⟩ := CounterPrograms.length_correct word
  let b : StructuredProgram.State 3 3 :=
    ⟨fun _ => false, fun i => if i = 1 then w else []⟩
  change Trace CounterPrograms.lengthProgram tc
    (initial CounterPrograms.lengthProgram word) (b.withPC none) at ht
  rw [← hproject] at ht
  let e := embedState reg counterStack q b
  have hcount : Eval countHeader tc q e :=
    eval_call_from_state CounterPrograms.lengthProgram reg counterStack q
      reg.injective counterStack.injective ht
  have hrun : Eval command (7*(d.stacks 258).length+5+(4+tc)) d e :=
    hcopy.seq (hstrip.seq hcount)
  have htbound : 7*(d.stacks 258).length+5+(4+tc) ≤ timeBound n := by
    rw [hword] at htc
    rw [hheader]
    simp only [Encoding.encodeNat, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    unfold timeBound
    omega
  refine ⟨_, e, w, htbound, ⟨hrun, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p c hp hc i
    have hbits := trace_dataBits (compiled command 256 256) hc
    have hi : (c.stacks i).length ≤ stackBits c.stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((c.stacks j).length))
        (Finset.mem_univ i)
    change stackBits c.stacks ≤ stackBits d.stacks + p at hbits
    exact hi.trans (hbits.trans (Nat.add_le_add_left (hp.trans htbound) _))
  · exact embedState_stack reg counterStack q b counterStack.injective 1
  · rw [← CounterPrograms.value_eq_toNat, hw, hword]
  · exact hlen.trans hword.le
  · exact embedState_stack reg counterStack q b counterStack.injective 0
  · exact embedState_stack reg counterStack q b counterStack.injective 2
  · intro i hi0 hi1 hi267
    have hnot : ¬ ∃ j, counterStack j = i := by
      rintro ⟨j, rfl⟩
      fin_cases j
      · exact hi0 rfl
      · exact hi267 rfl
      · exact hi1 rfl
    exact (embedState_stack_frame reg counterStack q b i hnot).trans (hqframe i hi0)

#print axioms execution
end GIR.Complexity.AmbientHeader
