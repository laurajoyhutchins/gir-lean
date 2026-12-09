import GIR.Complexity.Machine.ProducerSelectorBlock

/-! Measured loading of an unfiltered slot record. All the copies are
from the actual current key/axis sources, and no predicate is computed
by the source serializer. -/
namespace GIR.Complexity.ProducerSelectorBlock
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open GIR.Geography GIR.RobustRetrieval
open ProducerControl (radixWord copyWordResult copyWord_eval copyWord_output copyWord_stack_frame copyWord_register_frame)

private theorem transfer_eval (src dst : Fin 12) (hne : src ≠ dst)
    (bits : List Bool) (d : Data)
    (hs : d.stacks src = bits.reverse) (hd : d.stacks dst = []) :
    ∃ e, Eval (transfer src dst) (3*bits.length+3) d e ∧
      e.stacks src = [] ∧ e.stacks dst = bits ∧
      (∀ i, i ≠ src → i ≠ dst → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 9 → i ≠ 10 → e.regs i = d.regs i) := by
  let e : Data := ⟨readRegs d.regs 9 10 none,StackRoutines.transferStacks src dst d.stacks⟩
  have he : Eval (transfer src dst) (3*(d.stacks src).length+3) d e :=
    .call _ (ListRegisterProgram.transfer_run src dst 9 10 hne (by decide) d.regs d.stacks)
  rw [hs,List.length_reverse] at he
  refine ⟨e,he,StackRoutines.transferStacks_src src dst d.stacks hne,?_,?_,?_⟩
  · change (StackRoutines.transferStacks src dst d.stacks) dst = _
    rw [StackRoutines.transferStacks_dst,hs,hd,List.reverse_reverse,List.append_nil]
  · intro i hi hj
    exact StackRoutines.transferStacks_frame src dst i d.stacks hi hj
  · intro i hi hj
    exact StackRoutines.readRegs_frame d.regs 9 10 i none hi hj

private theorem field_eval (bits tail : List Bool) (d : Data)
    (hs : d.stacks 6 = true::(Encoding.frame bits++tail)) (hp : d.stacks 3 = []) :
    ∃ e, Eval readField (6*bits.length+5) d e ∧
      e.stacks 6 = tail ∧ e.stacks 3 = bits.reverse ∧
      (∀ i, i ≠ 6 → i ≠ 3 → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 9 → i ≠ 10 → i ≠ 11 → e.regs i = d.regs i) := by
  let e := RecordPrograms.state inner d false true (d.regs 11) tail bits.reverse
  refine ⟨e,readField_eval bits tail d hs hp,?_,?_,?_,?_⟩
  · exact RecordPrograms.state_source inner d false true (d.regs 11) tail bits.reverse
  · exact RecordPrograms.state_payload inner d false true (d.regs 11) tail bits.reverse
  · intro i hi hj
    exact RecordPrograms.state_stack_frame inner d false true (d.regs 11) tail bits.reverse i hi hj
  · intro i hi hj hk
    exact RecordPrograms.state_register_frame inner d false true (d.regs 11) tail bits.reverse i hi hj hk

structure SlotInput (u : Mask) (axis : Nat) (s : Slot) (d : Data) : Prop where
  record : d.stacks 7 = (payload s).reverse
  key : d.stacks 8 = u
  axisWord : d.stacks 9 = radixWord axis
  empty : ∀ i : Fin 12, i.val < 4 → d.stacks i = []
  innerEmpty : d.stacks 6 = []
  tmp : d.stacks 10 = []

set_option maxHeartbeats 4000000 in
/-- The two fields are physically consumed, including the inner
terminator. The routed variable index still has its reversed delimiter.
The two retained source words and all external ports are untouched. -/
theorem readSlot_eval (u : Mask) (axis : Nat) (s : Slot) (d : Data)
    (h : SlotInput u axis s d) :
    ∃ t e, t ≤ loadCost u axis s ∧ Eval readSlot t d e ∧
      ProducerSelectorRoute.Ready u s.mask axis s.edge.2 (projectState routeRegs routeStacks e) ∧
      e.stacks 6 = [] ∧ e.stacks 7 = [] ∧ e.stacks 10 = [] ∧
      (∀ i : Fin 12, 4 ≤ i.val → i ≠ 6 → i ≠ 7 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 15, 12 ≤ i.val → e.regs i = d.regs i) := by
  let idWord := radixWord s.edge.2
  let tail := true::(Encoding.frame idWord++[false])
  obtain ⟨a,ha,a7,a6,af,ar⟩ := transfer_eval 7 6 (by decide) (payload s) d h.record h.innerEmpty
  have a6' : a.stacks 6 = true::(Encoding.frame s.mask++tail) := a6
  have a3 : a.stacks 3 = [] := (af 3 (by decide) (by decide)).trans (h.empty 3 (by decide))
  obtain ⟨b,hb,b6,b3,bf,br⟩ := field_eval s.mask tail a a6' a3
  have b1 : b.stacks 1 = [] := (bf 1 (by decide) (by decide)).trans
    ((af 1 (by decide) (by decide)).trans (h.empty 1 (by decide)))
  obtain ⟨c,hc,c3,c1,cf,cr⟩ := transfer_eval 3 1 (by decide) s.mask b b3 b1
  have c6 : c.stacks 6 = tail := (cf 6 (by decide) (by decide)).trans b6
  obtain ⟨m,hm,m6,m3,mf,mr⟩ := field_eval idWord [false] c c6 c3
  let n := (StructuredProgram.Atom.pop (6 : Fin 12) (9 : Fin 15) 10).eval m
  have hn : Eval (atom (.pop 6 9 10)) 1 m n := .base (.atom _ _)
  have n6 : n.stacks 6 = [] := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,m6]
  have nf (i : Fin 12) (hi : i ≠ 6) : n.stacks i = m.stacks i := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hi]
  have nr (i : Fin 15) (hi : i ≠ 9) (hj : i ≠ 10) : n.regs i = m.regs i := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,hi,hj]
  have nframe (i : Fin 12) (h1 : i ≠ 1) (h3 : i ≠ 3) (h6 : i ≠ 6) (h7 : i ≠ 7) :
      n.stacks i = d.stacks i :=
    (nf i h6).trans ((mf i h6 h3).trans ((cf i h3 h1).trans ((bf i h6 h3).trans (af i h7 h6))))
  have n7 : n.stacks 7 = [] := (nf 7 (by decide)).trans
    ((mf 7 (by decide) (by decide)).trans ((cf 7 (by decide) (by decide)).trans
      ((bf 7 (by decide) (by decide)).trans a7)))
  have n1 : n.stacks 1 = s.mask :=
    (nf 1 (by decide)).trans ((mf 1 (by decide) (by decide)).trans c1)
  have n3 : n.stacks 3 = idWord.reverse := (nf 3 (by decide)).trans m3
  have n8 : n.stacks 8 = u :=
    (nframe 8 (by decide) (by decide) (by decide) (by decide)).trans h.key
  have n9 : n.stacks 9 = radixWord axis :=
    (nframe 9 (by decide) (by decide) (by decide) (by decide)).trans h.axisWord
  have n0 : n.stacks 0 = [] :=
    (nframe 0 (by decide) (by decide) (by decide) (by decide)).trans (h.empty 0 (by decide))
  have n2 : n.stacks 2 = [] :=
    (nframe 2 (by decide) (by decide) (by decide) (by decide)).trans (h.empty 2 (by decide))
  have n10 : n.stacks 10 = [] :=
    (nframe 10 (by decide) (by decide) (by decide) (by decide)).trans h.tmp
  let y := copyWordResult copyPorts 8 0 n
  have hy := copyWord_eval copyPorts 8 0 10 (by decide) (by decide) (by decide) (by decide) n n10
  have yf (i : Fin 12) (hi : i ≠ 0) : y.stacks i = n.stacks i :=
    copyWord_stack_frame copyPorts 8 0 i n hi
  have y0 : y.stacks 0 = u := by
    change (copyWordResult copyPorts 8 0 n).stacks 0 = _
    rw [copyWord_output,n8,n0,List.append_nil]
  let e := copyWordResult copyPorts 9 2 y
  have he := copyWord_eval copyPorts 9 2 10 (by decide) (by decide) (by decide) (by decide) y
    ((yf 10 (by decide)).trans n10)
  have ef (i : Fin 12) (hi : i ≠ 2) : e.stacks i = y.stacks i :=
    copyWord_stack_frame copyPorts 9 2 i y hi
  have e2 : e.stacks 2 = radixWord axis := by
    change (copyWordResult copyPorts 9 2 y).stacks 2 = _
    rw [copyWord_output,yf 9 (by decide),yf 2 (by decide),n9,n2,List.append_nil]
  have htrace := ha.seq (hb.seq (hc.seq (hm.seq (hn.seq (hy.seq (he.seq (.base (.skip _))))))))
  refine ⟨_,e,?_,htrace,?_,?_,?_,?_,?_,?_⟩
  · unfold loadCost
    have hl : idWord.length = s.edge.2+1 := by simp [idWord,radixWord]
    have ha' : (radixWord axis).length = axis+1 := by simp [radixWord]
    simp only [hl,n8,yf 9 (by decide),n9,ha']
    omega
  · exact ⟨(ef 0 (by decide)).trans y0,(ef 1 (by decide)).trans ((yf 1 (by decide)).trans n1),
      e2,(ef 3 (by decide)).trans ((yf 3 (by decide)).trans n3)⟩
  · exact (ef 6 (by decide)).trans ((yf 6 (by decide)).trans n6)
  · exact (ef 7 (by decide)).trans ((yf 7 (by decide)).trans n7)
  · exact (ef 10 (by decide)).trans ((yf 10 (by decide)).trans n10)
  · intro i hi h6 h7
    have h0 : i ≠ 0 := by intro he; subst i; omega
    have h1 : i ≠ 1 := by intro he; subst i; omega
    have h2 : i ≠ 2 := by intro he; subst i; omega
    have h3 : i ≠ 3 := by intro he; subst i; omega
    exact (ef i h2).trans ((yf i h0).trans (nframe i h1 h3 h6 h7))
  · intro i hi
    have h9 : i ≠ 9 := by intro he; subst i; omega
    have h10 : i ≠ 10 := by intro he; subst i; omega
    have h11 : i ≠ 11 := by intro he; subst i; omega
    exact (copyWord_register_frame copyPorts 9 2 y i h9 h10).trans
      ((copyWord_register_frame copyPorts 8 0 n i h9 h10).trans
        ((nr i h9 h10).trans ((mr i h9 h10 h11).trans ((cr i h9 h10).trans
          ((br i h9 h10 h11).trans (ar i h9 h10))))))

#print axioms readSlot_eval
end GIR.Complexity.ProducerSelectorBlock
