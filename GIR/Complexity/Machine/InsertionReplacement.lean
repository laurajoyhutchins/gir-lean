import GIR.Complexity.Machine.InsertionCoefficientRouting
import GIR.Complexity.Machine.ProducerFrameMachine

/-! P06: actual replacement payload construction on the insertion ports.
The reversed query on 7 and canonical sum on 13/25 are preserved.
The output on 22 is the reversed exact TermWords payload. Ports 19–23
are fixed scratch; no coordinate or coefficient is encoded externally. -/
namespace GIR.Complexity.InsertionReplacement
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open InsertionCoefficientRouting (Data Code)
open InsertionKeyMachine (keyPayload)
open SubexpNormalizeProgram (filterState)

def copied (src dst : Fin 24) (d : Data) : Data :=
  ⟨readRegs d.regs 29 30 none,StackRoutines.copyStacks src dst d.stacks⟩

def moved (src dst : Fin 24) (d : Data) : Data :=
  ⟨readRegs d.regs 29 30 none,StackRoutines.transferStacks src dst d.stacks⟩

def copy (src dst : Fin 24) : Code := .call (StackRoutines.copyProgram src dst 23 29 30)
def transfer (src dst : Fin 24) : Code := .call (StackRoutines.transferProgram src dst 29 30)

theorem copy_eval (src dst : Fin 24) (d : Data)
    (hsd : src ≠ dst) (hst : src ≠ 23) (htd : (23 : Fin 24) ≠ dst)
    (ht : d.stacks 23 = []) :
    Eval (copy src dst) (7*(d.stacks src).length+5) d (copied src dst d) :=
  .call _ (ListRegisterProgram.copy_run src dst 23 29 30 hsd hst htd
    (by decide) d.regs d.stacks ht)

theorem transfer_eval (src dst : Fin 24) (d : Data) (hne : src ≠ dst) :
    Eval (transfer src dst) (3*(d.stacks src).length+3) d (moved src dst d) :=
  .call _ (ListRegisterProgram.transfer_run src dst 29 30 hne (by decide) d.regs d.stacks)

def reverseCopy (src dst : Fin 24) : Code := .seq (copy src 20) (transfer 20 dst)

theorem reverseCopy_eval (src dst : Fin 24) (d : Data)
    (hs : src ≠ 20) (ht : src ≠ 23) (hd : dst ≠ 20)
    (h20 : d.stacks 20 = []) (h23 : d.stacks 23 = []) (he : d.stacks dst = []) :
    ∃ out : Data, Eval (reverseCopy src dst) (10*(d.stacks src).length+8) d out ∧
      out.stacks = Function.update d.stacks dst (d.stacks src).reverse ∧
      (∀ i : Fin 32, i ≠ 29 → i ≠ 30 → out.regs i = d.regs i) := by
  let a := copied src 20 d
  let out := moved 20 dst a
  have ha : Eval (copy src 20) (7*(d.stacks src).length+5) d a :=
    copy_eval src 20 d hs ht (by decide) h23
  have hb : Eval (transfer 20 dst) (3*(d.stacks src).length+3) a out := by
    have hh := transfer_eval 20 dst a (Ne.symm hd)
    have hword : a.stacks 20 = d.stacks src := by simp [a,copied,StackRoutines.copyStacks,h20]
    rw [hword] at hh
    exact hh
  refine ⟨out,by
    change Eval (.seq (copy src 20) (transfer 20 dst)) _ d out
    rw [← show (7*(d.stacks src).length+5)+(3*(d.stacks src).length+3) = 10*(d.stacks src).length+8 by omega]
    exact ha.seq hb,?_,?_⟩
  · funext i
    by_cases hi : i = dst
    · subst i
      simp [out,moved,a,copied,StackRoutines.transferStacks,StackRoutines.copyStacks,
        h20,he,hd]
    by_cases h : i = 20
    · subst i
      simp [out,moved,a,copied,StackRoutines.transferStacks,StackRoutines.copyStacks,
        h20,hd,Ne.symm hd]
    · simp [out,moved,a,copied,StackRoutines.transferStacks,StackRoutines.copyStacks,hi,h]
  · intro i h29 h30
    simp [out,moved,a,copied,readRegs,h29,h30]

def headerRegs : Fin 3 → Fin 32 := ![29,30,25]
def headerStacks : Fin 4 → Fin 24 := ![0,7,19,21]
theorem headerRegs_inj : Function.Injective headerRegs := by decide
theorem headerStacks_inj : Function.Injective headerStacks := by decide

def header : Code := liftCommand ProducerFrameMachine.termHeader 3 2 headerRegs headerStacks

theorem header_eval (w : TermWords) (d : Data)
    (hq : d.stacks 19 = encodeRecords w.coordinates)
    (hm : d.stacks 21 = w.magnitude.reverse)
    (hs : d.regs 25 = w.negative) :
    ∃ out : Data, Eval header (5*w.magnitude.length+10) d out ∧
      out.stacks = Function.update (Function.update d.stacks 19 w.payload) 21 [] ∧
      out.regs 25 = d.regs 25 ∧ out.regs 4 = d.regs 4 := by
  let a := filterState (d.regs 29) (d.regs 30) w.negative (d.stacks 0)
    (d.stacks 7) (encodeRecords w.coordinates) w.magnitude.reverse
  let b := filterState true true w.negative (d.stacks 0) (d.stacks 7) w.payload []
  let out := embedState headerRegs headerStacks d b
  have ha : projectState headerRegs headerStacks d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> simp [a,filterState,projectState,headerRegs,hs]
    · funext i; fin_cases i <;> simp [a,filterState,projectState,headerStacks,hq,hm]
  have he := ProducerFrameMachine.termHeader_eval w (d.stacks 0) (d.stacks 7) (d.regs 29) (d.regs 30)
  change Eval ProducerFrameMachine.termHeader (5*w.magnitude.length+9) a b at he
  rw [← ha] at he
  have hrun : Eval header (5*w.magnitude.length+10) d out :=
    eval_liftCommand_from_state ProducerFrameMachine.termHeader 3 2 headerRegs headerStacks d
      headerRegs_inj headerStacks_inj he
  refine ⟨out,hrun,?_,?_,?_⟩
  · funext i
    by_cases h19 : i = 19
    · subst i
      have h := embedState_stack headerRegs headerStacks d b headerStacks_inj 2
      change out.stacks 19 = w.payload at h
      exact h
    by_cases h21 : i = 21
    · subst i
      have h := embedState_stack headerRegs headerStacks d b headerStacks_inj 3
      change out.stacks 21 = [] at h
      exact h
    simp only [Function.update_of_ne h19,Function.update_of_ne h21]
    by_cases h0 : i = 0
    · subst i
      exact embedState_stack headerRegs headerStacks d b headerStacks_inj 0
    by_cases h7 : i = 7
    · subst i
      exact embedState_stack headerRegs headerStacks d b headerStacks_inj 1
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    fin_cases j
    · exact h0 hj.symm
    · exact h7 hj.symm
    · exact h19 hj.symm
    · exact h21 hj.symm
  · exact (embedState_register headerRegs headerStacks d b headerRegs_inj 2).trans hs.symm
  · exact embedState_register_frame headerRegs headerStacks d b 4 (by decide)

def command : Code := .seq (reverseCopy 7 19)
  (.seq (reverseCopy 13 21) (.seq header (transfer 19 22)))

/-- Actual production of the replacement, with the original magnitude
and query still on their ports for cancellation and later insertions. -/
theorem command_eval (e : Exponent) (c : Int) (d : Data)
    (hq : d.stacks 7 = (keyPayload e).reverse)
    (hm : d.stacks 13 = binaryNat c.natAbs)
    (hs : d.regs 25 = decide (c < 0))
    (hc : ∀ i : Fin 24, 19 ≤ i.val → d.stacks i = []) :
    ∃ (t : Nat) (out : Data), Eval command t d out ∧
      t ≤ 10*(keyPayload e).length+15*(binaryNat c.natAbs).length+
        3*(termWords binaryNat (e,c)).payload.length+29 ∧
      out.stacks = Function.update d.stacks 22 (termWords binaryNat (e,c)).payload.reverse ∧
      out.regs 4 = d.regs 4 ∧ out.regs 25 = d.regs 25 := by
  let w := termWords binaryNat (e,c)
  obtain ⟨a,ha,has,har⟩ := reverseCopy_eval 7 19 d (by decide) (by decide) (by decide)
    (hc 20 (by decide)) (hc 23 (by decide)) (hc 19 (by decide))
  obtain ⟨b,hb,hbs,hbr⟩ := reverseCopy_eval 13 21 a (by decide) (by decide) (by decide)
    (by simp [has,hc 20 (by decide)]) (by simp [has,hc 23 (by decide)])
    (by simp [has,hc 21 (by decide)])
  have ha13 : a.stacks 13 = d.stacks 13 := by simp [has]
  have hb19 : b.stacks 19 = encodeRecords w.coordinates := by
    simp [hbs,has,hq,w,keyPayload,termWords]
  have hb21 : b.stacks 21 = w.magnitude.reverse := by simp [hbs,ha13,hm,w,termWords]
  have hb25 : b.regs 25 = w.negative := by
    rw [hbr 25 (by decide) (by decide),har 25 (by decide) (by decide)]
    exact hs
  obtain ⟨z,hz,hzs,hz25,hz4⟩ := header_eval w b hb19 hb21 hb25
  let out := moved 19 22 z
  have h19 : z.stacks 19 = w.payload := by simp [hzs]
  have h22 : z.stacks 22 = [] := by simp [hzs,hbs,has,hc 22 (by decide)]
  have he := transfer_eval 19 22 z (by decide)
  rw [h19] at he
  refine ⟨_,out,ha.seq (hb.seq (hz.seq he)),?_,?_,?_,?_⟩
  · rw [hq,ha13,hm,List.length_reverse]
    change _ ≤ 10*(keyPayload e).length+15*w.magnitude.length+3*w.payload.length+29
    have hh : w.magnitude = binaryNat c.natAbs := rfl
    rw [hh]
    omega
  · funext i
    by_cases h19' : i = 19
    · subst i
      simp [out,moved,StackRoutines.transferStacks,hc 19 (by decide)]
    by_cases h21' : i = 21
    · subst i
      simp [out,moved,StackRoutines.transferStacks,hzs,hc 21 (by decide)]
    by_cases h22' : i = 22
    · subst i
      simp [out,moved,StackRoutines.transferStacks,h19,h22,w]
    · simp [out,moved,StackRoutines.transferStacks,h19',h21',h22',hzs,hbs,has]
  · simpa [out,moved,readRegs,hz4,hbr 4 (by decide) (by decide),har 4 (by decide) (by decide)]
  · simpa [out,moved,readRegs,hz25,hbr 25 (by decide) (by decide),har 25 (by decide) (by decide)]

#print axioms reverseCopy_eval
#print axioms header_eval
#print axioms command_eval
end GIR.Complexity.InsertionReplacement
