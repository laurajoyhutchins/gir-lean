import GIR.Complexity.Machine.TermPairProduct

/-! P08/P07 boundary: charge the physical routing of the term-pair
product into the insertion worker's query ports. Insertion itself is
not called here. The first 32 registers and 24 stacks are the insertion
workspace; the following 30 registers and 21 stacks are the product
workspace. Stack 45 is dedicated routing scratch. -/
namespace GIR.Complexity.TermProductRouting
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls

abbrev Data := StructuredProgram.State 62 46
abbrev Code := Cmd 62 46

def productRegs : Fin 30 → Fin 62 := fun i => ⟨32+i.val,by omega⟩
def productStacks : Fin 21 → Fin 46 := fun i => ⟨24+i.val,by omega⟩

def keyPort : Fin 46 := productStacks (TermPairProduct.keyStacks 0)
def magnitudePort : Fin 46 := productStacks (TermPairProduct.coeffStacks 2)
def signPort : Fin 62 := productRegs (TermPairProduct.coeffRegs 10)

def reverseKey : Code := .call (StackRoutines.transferProgram keyPort 7 60 61)
def copyMagnitude : Code := .call (StackRoutines.copyProgram magnitudePort 12 45 60 61)
def copySign : Code := RecordPrograms.atom (.copy 24 signPort)
def command : Code := .seq reverseKey (.seq copyMagnitude copySign)

theorem reverseKey_eval (d : Data) (h7 : d.stacks 7 = []) :
    ∃ e : Data, Eval reverseKey (3*(d.stacks keyPort).length+3) d e ∧
      e.stacks = Function.update (Function.update d.stacks keyPort []) 7
        (d.stacks keyPort).reverse ∧ e.regs signPort = d.regs signPort := by
  let e : Data := ⟨readRegs d.regs 60 61 none,StackRoutines.transferStacks keyPort 7 d.stacks⟩
  refine ⟨e,.call _ (ListRegisterProgram.transfer_run keyPort 7 60 61
    (by decide) (by decide) d.regs d.stacks),?_,?_⟩
  · funext i
    by_cases hi : i = keyPort
    · subst i
      simp [e,StackRoutines.transferStacks,keyPort,productStacks,TermPairProduct.keyStacks]
    by_cases h : i = 7
    · subst i
      simp [e,StackRoutines.transferStacks,h7,keyPort,productStacks,TermPairProduct.keyStacks]
    · simp [e,StackRoutines.transferStacks,hi,h]
  · simp [e,readRegs,signPort,productRegs,TermPairProduct.coeffRegs]

theorem copyMagnitude_eval (d : Data) (h12 : d.stacks 12 = [])
    (h45 : d.stacks 45 = []) :
    ∃ e : Data, Eval copyMagnitude (7*(d.stacks magnitudePort).length+5) d e ∧
      e.stacks = Function.update d.stacks 12 (d.stacks magnitudePort) ∧
      e.regs signPort = d.regs signPort := by
  let e : Data := ⟨readRegs d.regs 60 61 none,
    StackRoutines.copyStacks magnitudePort 12 d.stacks⟩
  refine ⟨e,.call _ (ListRegisterProgram.copy_run magnitudePort 12 45 60 61
    (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h45),?_,?_⟩
  · funext i
    by_cases hi : i = 12
    · subst i
      simp [e,StackRoutines.copyStacks,h12,magnitudePort,productStacks,TermPairProduct.coeffStacks]
    by_cases ht : i = 45
    · subst i
      simp [e,StackRoutines.copyStacks,h45,magnitudePort,productStacks,TermPairProduct.coeffStacks]
    · simp [e,StackRoutines.copyStacks,hi,ht]
  · simp [e,readRegs,signPort,productRegs,TermPairProduct.coeffRegs]

theorem copySign_eval (d : Data) :
    ∃ e : Data, Eval copySign 1 d e ∧
      e.stacks = d.stacks ∧ e.regs = Function.update d.regs 24 (d.regs signPort) := by
  let e := (StructuredProgram.Atom.copy (24 : Fin 62) signPort).eval d
  exact ⟨e,.base (.atom _ _),rfl,rfl⟩

/-- The query is reversed by a real transfer, the coefficient copied
in forward orientation, and the sign copied by one actual instruction.
Every insertion stack other than 7 and 12 is unchanged, and the routing
scratch is empty again. The key source is consumed. -/
theorem command_eval (d : Data) (h7 : d.stacks 7 = [])
    (h12 : d.stacks 12 = []) (h45 : d.stacks 45 = []) :
    ∃ e : Data, Eval command
      (3*(d.stacks keyPort).length+7*(d.stacks magnitudePort).length+9) d e ∧
      e.stacks 7 = (d.stacks keyPort).reverse ∧
      e.stacks 12 = d.stacks magnitudePort ∧
      e.regs 24 = d.regs signPort ∧ e.stacks keyPort = [] ∧ e.stacks 45 = [] ∧
      (∀ i : Fin 46, i ≠ 7 → i ≠ 12 → i ≠ keyPort → e.stacks i = d.stacks i) := by
  obtain ⟨a,ha,has,har⟩ := reverseKey_eval d h7
  have ha12 : a.stacks 12 = [] := by simp [has,h12,keyPort,productStacks,TermPairProduct.keyStacks]
  have ha45 : a.stacks 45 = [] := by simp [has,h45,keyPort,productStacks,TermPairProduct.keyStacks]
  have ham : a.stacks magnitudePort = d.stacks magnitudePort := by
    simp [has,keyPort,magnitudePort,productStacks,TermPairProduct.keyStacks,TermPairProduct.coeffStacks]
  obtain ⟨b,hb,hbs,hbr⟩ := copyMagnitude_eval a ha12 ha45
  obtain ⟨e,he,hes,her⟩ := copySign_eval b
  rw [ham] at hb
  refine ⟨e,?_,?_,?_,?_,?_,?_,?_⟩
  · have hcost : (3*(d.stacks keyPort).length+3)+
        ((7*(d.stacks magnitudePort).length+5)+1) =
        3*(d.stacks keyPort).length+7*(d.stacks magnitudePort).length+9 := by omega
    rw [← hcost]
    exact ha.seq (hb.seq he)
  · simp [hes,hbs,has]
  · simp [hes,hbs,ham]
  · simp [her,hbr,har]
  · simp [hes,hbs,has,keyPort,productStacks,TermPairProduct.keyStacks]
  · simp [hes,hbs,has,h45,keyPort,productStacks,TermPairProduct.keyStacks]
  · intro i hi7 hi12 hik
    simp [hes,hbs,has,hi7,hi12,hik]

#print axioms reverseKey_eval
#print axioms copyMagnitude_eval
#print axioms copySign_eval
#print axioms command_eval
end GIR.Complexity.TermProductRouting
