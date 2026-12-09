import GIR.Complexity.Machine.TermHeaderMachine
import GIR.Complexity.Machine.InsertionKeyMachine
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Inspect one actual serialized polynomial term without losing its
original payload. The parsed magnitude and sign are retained for a hit;
the exact reversed record remains available for re-emission on a miss.
The query key is already loaded and is never decoded by the comparator. -/
namespace GIR.Complexity.InsertionRecordInspection
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open TermHeaderMachine (Data Code)
open InsertionKeyMachine (keyPayload)

-- Source 0, reversed current 1, header scratch 2,3, magnitude 4,
-- preserved original 5, reversed current key 6, query 7, scratch 8,9.
def preserve : Code := .call (StackRoutines.copyProgram 1 5 6 0 1)
def reverseKey : Code := .call (StackRoutines.transferProgram 2 6 0 1)
def cmpRegs : Fin 7 → Fin 16 := Fin.castAdd 9
def cmpStacks : Fin 5 → Fin 12 := ![0,6,7,8,9]
theorem cmpRegs_inj : Function.Injective cmpRegs := Fin.castAdd_injective 7 9
theorem cmpStacks_inj : Function.Injective cmpStacks := by decide

def compare : Code := liftCommand ExecCNFMembership.callback 0 0 cmpRegs cmpStacks
def command : Code := .seq preserve (.seq TermHeaderMachine.command (.seq reverseKey compare))

theorem compare_eval (e f : Exponent) (d : Data)
    (hc : d.stacks 6 = (keyPayload f).reverse)
    (hq : d.stacks 7 = (keyPayload e).reverse)
    (h8 : d.stacks 8 = []) (h9 : d.stacks 9 = []) :
    ∃ (t : Nat) (out : Data), Eval compare t d out ∧
      t ≤ 20*((keyPayload f).length+(keyPayload e).length+1)+1 ∧
      out.regs 4 = decide (e = f) ∧
      out.stacks 0 = d.stacks 0 ∧ out.stacks 6 = [] ∧
      out.stacks 7 = d.stacks 7 ∧ out.stacks 8 = [] ∧ out.stacks 9 = [] ∧
      out.stacks 4 = d.stacks 4 ∧ out.stacks 5 = d.stacks 5 ∧
      out.regs 12 = d.regs 12 ∧
      (∀ i : Fin 12, i ≠ 0 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → out.stacks i = d.stacks i) := by
  let a := projectState cmpRegs cmpStacks d
  obtain ⟨t,ht,b,he,hans,h0,h1,h2,h3,h4,_,_⟩ :=
    InsertionKeyMachine.compareKey_eval e f a hc hq h8 h9
  let out := embedState cmpRegs cmpStacks d b
  have he' : Eval compare (t+1) d out :=
    eval_liftCommand_from_state ExecCNFMembership.callback 0 0 cmpRegs cmpStacks d
      cmpRegs_inj cmpStacks_inj he
  refine ⟨t+1,out,he',Nat.add_le_add_right ht 1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (embedState_register cmpRegs cmpStacks d b cmpRegs_inj 4).trans hans
  · exact (embedState_stack cmpRegs cmpStacks d b cmpStacks_inj 0).trans h0
  · exact (embedState_stack cmpRegs cmpStacks d b cmpStacks_inj 1).trans h1
  · exact (embedState_stack cmpRegs cmpStacks d b cmpStacks_inj 2).trans h2
  · exact (embedState_stack cmpRegs cmpStacks d b cmpStacks_inj 3).trans h3
  · exact (embedState_stack cmpRegs cmpStacks d b cmpStacks_inj 4).trans h4
  · exact embedState_stack_frame cmpRegs cmpStacks d b 4 (by decide)
  · exact embedState_stack_frame cmpRegs cmpStacks d b 5 (by decide)
  · exact embedState_register_frame cmpRegs cmpStacks d b 12 (by decide)
  · intro i h0 h6 h7 h8 h9
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    fin_cases j
    · exact h0 hj.symm
    · exact h6 hj.symm
    · exact h7 hj.symm
    · exact h8 hj.symm
    · exact h9 hj.symm

/-- A complete actual record inspection: copy, parse, reverse the key,
and compare. No uncharged semantic projection feeds an executable call. -/
theorem command_eval (e f : Exponent) (v : Int) (d : Data)
    (hp : d.stacks 1 = (termWords binaryNat (f,v)).payload.reverse)
    (hclean : ∀ i : Fin 12, 2 ≤ i.val → i.val ≤ 6 → d.stacks i = [])
    (hq : d.stacks 7 = (keyPayload e).reverse)
    (h8 : d.stacks 8 = []) (h9 : d.stacks 9 = []) :
    ∃ (t : Nat) (out : Data), Eval command t d out ∧
      t ≤ 10*(termWords binaryNat (f,v)).payload.length+
        9*(termWords binaryNat (f,v)).magnitude.length+
        23*(keyPayload f).length+20*(keyPayload e).length+40 ∧
      out.regs 4 = decide (e = f) ∧
      out.regs 12 = (termWords binaryNat (f,v)).negative ∧
      out.stacks 0 = d.stacks 0 ∧
      out.stacks 4 = (termWords binaryNat (f,v)).magnitude ∧
      out.stacks 5 = (termWords binaryNat (f,v)).payload.reverse ∧
      out.stacks 7 = d.stacks 7 ∧ out.stacks 6 = [] ∧
      out.stacks 8 = [] ∧ out.stacks 9 = [] ∧
      out.stacks 1 = [] ∧ out.stacks 2 = [] ∧ out.stacks 3 = [] ∧
      out.stacks 10 = d.stacks 10 ∧ out.stacks 11 = d.stacks 11 := by
  let w := termWords binaryNat (f,v)
  let a : Data := ⟨readRegs d.regs 0 1 none,StackRoutines.copyStacks 1 5 d.stacks⟩
  have ha : Eval preserve (7*w.payload.length+5) d a := by
    have h := ListRegisterProgram.copy_run (r := 16) (s := 12) 1 5 6 0 1
      (by decide) (by decide) (by decide) (by decide) d.regs d.stacks (hclean 6 (by decide) (by decide))
    rw [hp,List.length_reverse] at h
    exact .call _ h
  have ha1 : a.stacks 1 = w.payload.reverse := by simp [a,StackRoutines.copyStacks,hp,w]
  have ha5 : a.stacks 5 = w.payload.reverse := by
    simp [a,StackRoutines.copyStacks,hp,w,hclean 5 (by decide) (by decide)]
  obtain ⟨b,hb,hsg,hb1,hb2,hb3,hb4,hbs,_⟩ := TermHeaderMachine.command_eval w a ha1
    (by simp [a,StackRoutines.copyStacks,hclean 2 (by decide) (by decide)])
    (by simp [a,StackRoutines.copyStacks,hclean 3 (by decide) (by decide)])
    (by simp [a,StackRoutines.copyStacks,hclean 4 (by decide) (by decide)])
  have hk : b.stacks 2 = keyPayload f := hb2
  have hb6 : b.stacks 6 = [] := by
    rw [hbs 6 (by decide) (by decide) (by decide) (by decide)]
    simp [a,StackRoutines.copyStacks,hclean 6 (by decide) (by decide)]
  let c : Data := ⟨readRegs b.regs 0 1 none,StackRoutines.transferStacks 2 6 b.stacks⟩
  have hc : Eval reverseKey (3*(keyPayload f).length+3) b c := by
    have h := ListRegisterProgram.transfer_run (r := 16) (s := 12) 2 6 0 1
      (by decide) (by decide) b.regs b.stacks
    rw [hk] at h
    exact .call _ h
  have hc6 : c.stacks 6 = (keyPayload f).reverse := by simp [c,StackRoutines.transferStacks,hk,hb6]
  have hc7 : c.stacks 7 = d.stacks 7 := by
    simp [c,StackRoutines.transferStacks,hbs 7 (by decide) (by decide) (by decide) (by decide),a,StackRoutines.copyStacks]
  have hc8 : c.stacks 8 = [] := by
    simp [c,StackRoutines.transferStacks,hbs 8 (by decide) (by decide) (by decide) (by decide),a,StackRoutines.copyStacks,h8]
  have hc9 : c.stacks 9 = [] := by
    simp [c,StackRoutines.transferStacks,hbs 9 (by decide) (by decide) (by decide) (by decide),a,StackRoutines.copyStacks,h9]
  obtain ⟨t,out,he,ht,heq,ho0,ho6,ho7,ho8,ho9,ho4,ho5,hos,hframe⟩ :=
    compare_eval e f c hc6 (hc7.trans hq) hc8 hc9
  refine ⟨_,out,ha.seq (hb.seq (hc.seq he)),?_,heq,?_,?_,?_,?_,ho7.trans hc7,ho6,ho8,ho9,?_,?_,?_,?_,?_⟩
  · change t ≤ 20*((keyPayload f).length+(keyPayload e).length+1)+1 at ht
    change (7*w.payload.length+5)+((3*w.payload.length+9*w.magnitude.length+11)+
      ((3*(keyPayload f).length+3)+(t))) ≤
      10*w.payload.length+9*w.magnitude.length+23*(keyPayload f).length+20*(keyPayload e).length+40
    omega
  · rw [hos]
    simpa [c,readRegs,w] using hsg
  · rw [ho0]
    simp [c,StackRoutines.transferStacks,hbs 0 (by decide) (by decide) (by decide) (by decide),a,StackRoutines.copyStacks]
  · rw [ho4]
    simp [c,StackRoutines.transferStacks,hb4,w]
  · rw [ho5]
    simp [c,StackRoutines.transferStacks,hbs 5 (by decide) (by decide) (by decide) (by decide),ha5,w]

  · rw [hframe 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [c,StackRoutines.transferStacks,hb1]
  · rw [hframe 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [c,StackRoutines.transferStacks]
  · rw [hframe 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [c,StackRoutines.transferStacks,hb3]
  · rw [hframe 10 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [c,StackRoutines.transferStacks,hbs 10 (by decide) (by decide) (by decide) (by decide),a,StackRoutines.copyStacks]
  · rw [hframe 11 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [c,StackRoutines.transferStacks,hbs 11 (by decide) (by decide) (by decide) (by decide),a,StackRoutines.copyStacks]

#print axioms compare_eval
#print axioms command_eval
end GIR.Complexity.InsertionRecordInspection
