import GIR.Complexity.Machine.MeasuredPolynomialProduct

/-! Reuse the actual fixed multiplication workspace for the next factor.
The next right operand is supplied as a reversed framed polynomial in
stack 46. The old output on stack 0 moves to left input 51, the obsolete
right archive 49 is cleared, and the new right operand moves into 49.
The new accumulator receives the single empty-list terminator. Stack
48 is temporary and restored empty. Loading the next factor onto 46
is an explicit input boundary, not performed by this command. -/
namespace GIR.Complexity.ProductHandoff
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open PairReplay (Data Code)
open MeasuredPolynomialFold (encodeTerm)

def clearOld : Code := .call (StackRoutines.clearProgram 49 62 63)
def transfer (i j : Fin 52) : Code := .call (StackRoutines.transferProgram i j 62 63)
def resetOutput : Code := .seq (RecordPrograms.atom (.set 62 false))
  (RecordPrograms.atom (.push 0 62))

def command : Code := .seq clearOld (.seq (transfer 46 49)
  (.seq (transfer 0 48) (.seq (transfer 48 51) resetOutput)))

def cleared (d : Data) : Data :=
  ⟨readRegs d.regs 62 63 none, StackRoutines.clearStacks 49 d.stacks⟩

def moved (i j : Fin 52) (d : Data) : Data :=
  ⟨readRegs d.regs 62 63 none, StackRoutines.transferStacks i j d.stacks⟩

theorem clear_eval (d : Data) :
    Eval clearOld (2*(d.stacks 49).length+3) d (cleared d) :=
  .call _ (ListRegisterProgram.clear_run 49 62 63 d.regs d.stacks)

theorem transfer_eval (i j : Fin 52) (d : Data) (h : i ≠ j) :
    Eval (transfer i j) (3*(d.stacks i).length+3) d (moved i j d) :=
  .call _ (ListRegisterProgram.transfer_run i j 62 63 h (by decide) d.regs d.stacks)

theorem reset_eval (d : Data) :
    ∃ e : Data, Eval resetOutput 2 d e ∧
      e.stacks = Function.update d.stacks 0 (false::d.stacks 0) := by
  let a := (StructuredProgram.Atom.set (62 : Fin 68) false).eval d
  let e := (StructuredProgram.Atom.push (0 : Fin 52) 62).eval a
  refine ⟨e,(Eval.base (StructuredProgram.Eval.atom _ d)).seq
    (Eval.base (StructuredProgram.Eval.atom _ a)),?_⟩
  simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
    StructuredProgram.State.ofCfg,execInstr]

/-- Exact measured routing, independently of the meaning of the words.
No scratch word is preloaded except the actual next operand. -/
theorem command_eval (d : Data) (h48 : d.stacks 48 = []) (h51 : d.stacks 51 = []) :
    ∃ e : Data,
      Eval command
        ((2*(d.stacks 49).length+3)+(3*(d.stacks 46).length+3)+
          (3*(d.stacks 0).length+3)+(3*(d.stacks 0).length+3)+2) d e ∧
      e.stacks = Function.update
        (Function.update
          (Function.update
            (Function.update d.stacks 46 []) 49 (d.stacks 46).reverse)
          51 (d.stacks 0)) 0 [false] := by
  let a := cleared d
  let b := moved 46 49 a
  let c := moved 0 48 b
  let z := moved 48 51 c
  have ha := clear_eval d
  have hb := transfer_eval 46 49 a (by decide)
  have hc := transfer_eval 0 48 b (by decide)
  have hz := transfer_eval 48 51 c (by decide)
  have h46 : a.stacks 46 = d.stacks 46 := by simp [a,cleared,StackRoutines.clearStacks]
  have h0 : b.stacks 0 = d.stacks 0 := by
    simp [b,moved,a,cleared,StackRoutines.transferStacks,StackRoutines.clearStacks]
  have h48' : c.stacks 48 = (d.stacks 0).reverse := by
    simp [c,moved,b,a,cleared,StackRoutines.transferStacks,StackRoutines.clearStacks,h48]
  obtain ⟨e,he,hes⟩ := reset_eval z
  rw [h46] at hb
  rw [h0] at hc
  rw [h48',List.length_reverse] at hz
  refine ⟨e,?_,?_⟩
  · have ht := ha.seq (hb.seq (hc.seq (hz.seq he)))
    have htime : (2*(d.stacks 49).length+3)+(3*(d.stacks 46).length+3)+
        (3*(d.stacks 0).length+3)+(3*(d.stacks 0).length+3)+2 =
        (2*(d.stacks 49).length+3)+((3*(d.stacks 46).length+3)+
          ((3*(d.stacks 0).length+3)+((3*(d.stacks 0).length+3)+2))) := by omega
    rw [htime]
    exact ht
  · rw [hes]
    funext i
    fin_cases i <;> simp [z,c,b,a,moved,cleared,StackRoutines.transferStacks,
      StackRoutines.clearStacks,h48,h51]

/-- A new factor is present on a real staging port. It is not encoded
by the machine theorem itself. This specification only identifies the
exact already serialized bits at that port. -/
def staged (d : Data) (q : Poly) : Data :=
  ⟨d.regs,Function.update d.stacks 46 (encodeRecords (q.map encodeTerm)).reverse⟩

/-- After the handoff, the next multiplication starts with the actual
previous output and next operand, and a clean accumulator. -/
theorem ready_next (old p q : Poly) (d : Data)
    (hd : MeasuredPolynomialProduct.ready old d p) (h51 : d.stacks 51 = []) :
    ∃ t e, Eval command t (staged d q) e ∧
      t ≤ 2*(encodeRecords (old.map encodeTerm)).length+
        3*(encodeRecords (q.map encodeTerm)).length+
        6*(encodeRecords (InsertionRecordIterator.records p)).length+14 ∧
      MeasuredPolynomialProduct.ready q e [] ∧
      e.stacks 51 = encodeRecords (InsertionRecordIterator.records p) := by
  rcases hd with ⟨hp,h35,h24,h46,h47,h48,h49,h50⟩
  rcases hp with ⟨h0,h10,hlo,h36,hhi⟩
  have hs48 : (staged d q).stacks 48 = [] := by simp [staged,h48]
  have hs51 : (staged d q).stacks 51 = [] := by simp [staged,h51]
  obtain ⟨e,he,hes⟩ := command_eval (staged d q) hs48 hs51
  have h0' : d.stacks 0 = encodeRecords (InsertionRecordIterator.records p) := h0
  have hs : e.stacks = Function.update
      (Function.update
        (Function.update d.stacks 49 (encodeRecords (q.map encodeTerm)))
        51 (encodeRecords (InsertionRecordIterator.records p))) 0 [false] := by
    rw [hes]
    funext i
    fin_cases i <;> simp [staged,h0',h46]
  have hf (i : Fin 52) (h0i : i ≠ 0) (h49i : i ≠ 49) (h51i : i ≠ 51) :
      e.stacks i = d.stacks i := by simp [hs,h0i,h49i,h51i]
  refine ⟨_,e,he,?_,?_,?_⟩
  · simp [staged,h49,h0']
    omega
  · refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · change e.stacks 0 = encodeRecords (InsertionRecordIterator.records [])
      simpa only [InsertionRecordIterator.records,List.map_nil,encodeRecords] using (show e.stacks 0 = [false] by simp [hs])
    · exact (hf 10 (by decide) (by decide) (by decide)).trans h10
    · intro i hi hi0 hi10
      change e.stacks (PairReplay.stackMap i) = []
      have hv : (PairReplay.stackMap i).val < 46 := i.isLt
      have hz : PairReplay.stackMap i ≠ 0 := by
        intro h; apply hi0; apply Fin.ext; exact congrArg (fun x : Fin 52 => x.val) h
      have h49i : PairReplay.stackMap i ≠ 49 := by intro h; rw [h] at hv; omega
      have h51i : PairReplay.stackMap i ≠ 51 := by intro h; rw [h] at hv; omega
      exact (hf _ hz h49i h51i).trans (hlo i hi hi0 hi10)
    · exact (hf 36 (by decide) (by decide) (by decide)).trans h36
    · intro i hi hi24 hi35 hi36
      change e.stacks (PairReplay.stackMap i) = []
      have hv : (PairReplay.stackMap i).val < 46 := i.isLt
      have hz : PairReplay.stackMap i ≠ 0 := by
        intro h; have h' := congrArg Fin.val h
        change i.val = 0 at h'; omega
      have h49i : PairReplay.stackMap i ≠ 49 := by intro h; rw [h] at hv; omega
      have h51i : PairReplay.stackMap i ≠ 51 := by intro h; rw [h] at hv; omega
      exact (hf _ hz h49i h51i).trans (hhi i hi hi24 hi35 hi36)
    · exact (hf 35 (by decide) (by decide) (by decide)).trans h35
    · exact (hf 24 (by decide) (by decide) (by decide)).trans h24
    · exact (hf 46 (by decide) (by decide) (by decide)).trans h46
    · exact (hf 47 (by decide) (by decide) (by decide)).trans h47
    · exact (hf 48 (by decide) (by decide) (by decide)).trans h48
    · simp [hs]
    · exact (hf 50 (by decide) (by decide) (by decide)).trans h50
  · simp [hs]

#print axioms command_eval
#print axioms ready_next
end GIR.Complexity.ProductHandoff
