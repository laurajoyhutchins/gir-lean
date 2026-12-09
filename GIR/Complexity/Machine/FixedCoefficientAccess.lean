import GIR.Complexity.Machine.FixedCoefficientCursor
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram
import Mathlib.Tactic.FinCases

/-! Open a fixed-width cell once, execute a caller-supplied physical
service, and close it. The cursor and the two restoring transfers are
existing finite programs. Offsets and widths are preloaded unary words;
their construction is not free. The service must prove its actual Eval
and preserve the open-cell frame. -/
namespace GIR.Complexity.FixedCoefficientAccess
open OAI.Algorithms.SubexponentialSAT
open StructuredCalls BitProgram
open FixedCoefficientTape

abbrev Data := StructuredProgram.State 2 5
abbrev Code := Cmd 2 5

def zeroRegs : Fin 2 → Bool := fun _ => false

def data (regs : Fin 2 → Bool) (tape offset prefix width cell : List Bool) : Data :=
  ⟨regs, ![tape,offset,prefix,width,cell]⟩

def closed (regs : Fin 2 → Bool) (tape : List Bool) (p w : Nat) : Data :=
  data regs tape (List.replicate p true) [] (List.replicate w true) []

def opened (regs : Fin 2 → Bool) (pre tail cell : List Bool) : Data :=
  data regs tail [] pre.reverse [] cell.reverse

def seekPorts : Fin 3 → Fin 5 := ![0,1,2]
def cellPorts : Fin 3 → Fin 5 := ![0,3,4]
theorem seekPorts_inj : Function.Injective seekPorts := by decide
theorem cellPorts_inj : Function.Injective cellPorts := by decide

def prefixCall (ports : Fin 3 → Fin 5) : Code :=
  .call (ProgramLinking.liftProgram FixedCoefficientCursor.program id ports)

/-- One shared lifting rule for both seek and extraction. The frame rule
is a proof of state equality, not an instruction accessing a host array. -/
private theorem prefixCall_eval (ports : Fin 3 → Fin 5) (hp : Function.Injective ports)
    (d e : Data) (pre tail acc : List Bool)
    (hstart : projectState id ports d =
      FixedCoefficientCursor.data d.regs (pre++tail) pre.length acc)
    (hend : embedState id ports d
      (FixedCoefficientCursor.ready tail 0 (pre.reverse++acc)) = e) :
    Eval (prefixCall ports) (5*pre.length+3) d e := by
  have ht := StructuredProgram.compiled_halt_trace
    (FixedCoefficientCursor.command_eval d.regs pre tail acc) 0 2
  rw [← hstart] at ht
  have h := eval_call_from_state FixedCoefficientCursor.program id ports d
    Function.injective_id hp ht
  rw [hend] at h
  simpa [prefixCall,Nat.add_assoc] using h

def openCell : Code := .seq (prefixCall seekPorts) (prefixCall cellPorts)

/-- Both counts are consumed. The suffix is untouched and the two
extracted words are reversed on their designated ports. -/
theorem openCell_eval (regs : Fin 2 → Bool) (pre word tail : List Bool) :
    Eval openCell (5*(pre.length+word.length)+6)
      (closed regs (pre++word++tail) pre.length word.length)
      (opened zeroRegs pre tail word) := by
  let d := closed regs (pre++word++tail) pre.length word.length
  let m := data zeroRegs (word++tail) [] pre.reverse (List.replicate word.length true) []
  let e := opened zeroRegs pre tail word
  have hs : projectState id seekPorts d =
      FixedCoefficientCursor.data d.regs (pre++(word++tail)) pre.length [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [projectState,seekPorts,d,closed,data,FixedCoefficientCursor.data,
      List.append_assoc]
  have hm : embedState id seekPorts d
      (FixedCoefficientCursor.ready (word++tail) 0 (pre.reverse++[])) = m := by
    apply embedState_eq_of_ports id seekPorts d m _ Function.injective_id seekPorts_inj
    · intro i; rfl
    · intro i hi; exact False.elim (hi ⟨i,rfl⟩)
    · intro i; fin_cases i <;> simp [m,data,seekPorts,FixedCoefficientCursor.ready,
        FixedCoefficientCursor.data]
    · intro i hi
      fin_cases i
      · exact False.elim (hi ⟨0,rfl⟩)
      · exact False.elim (hi ⟨1,rfl⟩)
      · exact False.elim (hi ⟨2,rfl⟩)
      · rfl
      · rfl
  have ht : projectState id cellPorts m =
      FixedCoefficientCursor.data m.regs (word++tail) word.length [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [projectState,cellPorts,m,data,FixedCoefficientCursor.data]
  have he : embedState id cellPorts m
      (FixedCoefficientCursor.ready tail 0 (word.reverse++[])) = e := by
    apply embedState_eq_of_ports id cellPorts m e _ Function.injective_id cellPorts_inj
    · intro i; rfl
    · intro i hi; exact False.elim (hi ⟨i,rfl⟩)
    · intro i; fin_cases i <;> simp [e,opened,data,cellPorts,FixedCoefficientCursor.ready,
        FixedCoefficientCursor.data]
    · intro i hi
      fin_cases i
      · exact False.elim (hi ⟨0,rfl⟩)
      · rfl
      · rfl
      · exact False.elim (hi ⟨1,rfl⟩)
      · exact False.elim (hi ⟨2,rfl⟩)
  have h := Eval.seq
    (prefixCall_eval seekPorts seekPorts_inj d m pre (word++tail) [] hs hm)
    (prefixCall_eval cellPorts cellPorts_inj m e word tail [] ht he)
  change Eval openCell _ d e
  rw [show 5*(pre.length+word.length)+6 =
      (5*pre.length+3)+(5*word.length+3) by omega]
  exact h

def transfer (src : Fin 5) : Code := .call (StackRoutines.transferProgram src 0 0 1)

private theorem transfer_eval (src : Fin 5) (d : Data) (hs : src ≠ 0) :
    Eval (transfer src) (3*(d.stacks src).length+3) d
      ⟨readRegs d.regs 0 1 none,StackRoutines.transferStacks src 0 d.stacks⟩ :=
  .call _ (ListRegisterProgram.transfer_run src 0 0 1 hs (by decide) d.regs d.stacks)

def closeCell : Code := .seq (transfer 4) (transfer 2)

/-- Restore the replacement and prefix. All four work stacks are empty;
nothing scans the remaining suffix. The word is supplied by the service. -/
theorem closeCell_eval (regs : Fin 2 → Bool) (pre tail word : List Bool) :
    Eval closeCell (3*(pre.length+word.length)+6)
      (opened regs pre tail word)
      (closed zeroRegs (pre++word++tail) 0 0) := by
  let d := opened regs pre tail word
  let m := data zeroRegs (word++tail) [] pre.reverse [] []
  let e := closed zeroRegs (pre++word++tail) 0 0
  have h1 := transfer_eval 4 d (by decide)
  have hm : (⟨readRegs d.regs 0 1 none,StackRoutines.transferStacks 4 0 d.stacks⟩ : Data) = m := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [m,data,zeroRegs,readRegs]
    · funext i
      fin_cases i <;> simp [d,m,opened,data,StackRoutines.transferStacks]
  have hl1 : (d.stacks 4).length = word.length := by simp [d,opened,data]
  rw [hm,hl1] at h1
  have h2 := transfer_eval 2 m (by decide)
  have he : (⟨readRegs m.regs 0 1 none,StackRoutines.transferStacks 2 0 m.stacks⟩ : Data) = e := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [e,closed,data,zeroRegs,readRegs]
    · funext i
      fin_cases i <;> simp [m,e,closed,data,StackRoutines.transferStacks,List.append_assoc]
  have hl2 : (m.stacks 2).length = pre.length := by simp [m,data]
  rw [he,hl2] at h2
  change Eval closeCell _ d e
  rw [show 3*(pre.length+word.length)+6 = (3*word.length+3)+(3*pre.length+3) by omega]
  exact Eval.seq h1 h2

/-- One common physical access wrapper. An arbitrary service is not
assumed to work: its concrete execution and frame are premises. -/
def access (service : Code) : Code := .seq openCell (.seq service closeCell)

theorem access_eval (service : Code) (regs after : Fin 2 → Bool)
    (pre old new tail : List Bool) (t : Nat) (hw : new.length = old.length)
    (hs : Eval service t (opened zeroRegs pre tail old) (opened after pre tail new)) :
    Eval (access service) (8*(pre.length+old.length)+12+t)
      (closed regs (pre++old++tail) pre.length old.length)
      (closed zeroRegs (pre++new++tail) 0 0) := by
  have h := Eval.seq (openCell_eval regs pre old tail)
    (Eval.seq hs (closeCell_eval after pre tail new))
  rw [hw] at h
  rw [show 8*(pre.length+old.length)+12+t =
    (5*(pre.length+old.length)+6)+(t+(3*(pre.length+old.length)+6)) by omega]
  exact h

/-- The physical frame agrees with the actual fixed-width signed table.
The service receives the old encoded coefficient on stack 4. -/
theorem cellAccess_eval (service : Code) (regs after : Fin 2 → Bool)
    (w : Nat) (pre post : List Int) (z v : Int) (t : Nat)
    (hs : Eval service t (opened zeroRegs (encodeTable w pre) (encodeTable w post) (encodeCell w z))
      (opened after (encodeTable w pre) (encodeTable w post) (encodeCell w v))) :
    Eval (access service) (8*((pre.length+1)*(w+1))+12+t)
      (closed regs (encodeTable w (pre++z::post)) (pre.length*(w+1)) (w+1))
      (closed zeroRegs (encodeTable w (pre++v::post)) 0 0) := by
  have h := access_eval service regs after (encodeTable w pre) (encodeCell w z)
    (encodeCell w v) (encodeTable w post) t (by simp) hs
  simp only [encodeTable_length,encodeCell_length] at h
  simpa [encodeTable,List.flatMap_append,List.append_assoc,Nat.add_mul,Nat.one_mul] using h

/-- A uniform charge for the access overhead only. It covers the farthest
cell and does not count the caller's token generation or arithmetic. -/
theorem access_overhead_le (D w i : Nat) (hi : i < D) :
    8*((i+1)*(w+1))+12 ≤ 8*(D*(w+1))+12 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 8 (by
    exact Nat.mul_le_mul_right _ (by omega : i+1 ≤ D))) 12

#print axioms openCell_eval
#print axioms closeCell_eval
#print axioms access_eval
#print axioms cellAccess_eval
#print axioms access_overhead_le
end GIR.Complexity.FixedCoefficientAccess
