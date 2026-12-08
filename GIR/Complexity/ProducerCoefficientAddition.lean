import GIR.Complexity.ProducerCoefficientMachine
import OAI.Algorithms.SubexponentialSAT.SaturatingSubtractionProgram
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryCompareProgram

/-! Fixed source-preserving coefficient arithmetic for sparse insertion.
The same operand, output and scratch ports as the product machine are
used. The destructive comparison is executed on charged copies. Both
orders of subtraction use the existing saturating subtraction program.
No arithmetic on a decoded Nat or Int occurs in the command. -/
namespace GIR.Complexity.ProducerCoefficientAddition
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic
open ProducerCoefficientMachine (Data Code arithmeticPorts lowRegs ready atom signedValue)

abbrev Local := StructuredProgram.State 8 8
abbrev LocalCode := Cmd 8 8

def comparePorts : Fin 2 → Fin 8 := ![3,4]
theorem comparePorts_inj : Function.Injective comparePorts := by decide

def compareLocal : LocalCode :=
  .seq (ArithmeticCalls.copyAt 0 3 5)
    (.seq (ArithmeticCalls.copyAt 1 4 5)
      (.call (ProgramLinking.liftProgram BinaryCompareProgram.Compare.program id comparePorts)))

/-- Only registers change at the end of comparison. The two copies
and both scratch stacks have actually been consumed. -/
theorem compareLocal_eval (d : Local)
    (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) (h5 : d.stacks 5 = []) :
    ∃ (t : Nat) (e : Local), Eval compareLocal t d e ∧
      t ≤ 17*((d.stacks 0).length+(d.stacks 1).length)+16 ∧
      e.stacks = d.stacks ∧
      (e.regs 0 = true ↔ BinaryArithmetic.toNat (d.stacks 0) < BinaryArithmetic.toNat (d.stacks 1)) := by
  let a := ArithmeticCalls.afterCopy 0 3 d
  let b := ArithmeticCalls.afterCopy 1 4 a
  have ha : Eval (ArithmeticCalls.copyAt 0 3 5) (7*(d.stacks 0).length+5) d a :=
    ArithmeticCalls.copyAt_eval 0 3 5 d (by decide) (by decide) (by decide) h3 h5
  have ha1 : a.stacks 1 = d.stacks 1 := by simp [a,ArithmeticCalls.afterCopy]
  have hb : Eval (ArithmeticCalls.copyAt 1 4 5) (7*(d.stacks 1).length+5) a b := by
    rw [← ha1]
    exact ArithmeticCalls.copyAt_eval 1 4 5 a (by decide) (by decide) (by decide)
      (by simp [a,ArithmeticCalls.afterCopy,h4])
      (by simp [a,ArithmeticCalls.afterCopy,h5])
  have hb3 : b.stacks (comparePorts 0) = d.stacks 0 := by
    simp [b,a,comparePorts,ArithmeticCalls.afterCopy]
  have hb4 : b.stacks (comparePorts 1) = d.stacks 1 := by
    simp [b,a,comparePorts,ArithmeticCalls.afterCopy]
  obtain ⟨e,he,hcmp,_,hframe,hempty⟩ :=
    BinaryCompareProgram.compare_call id comparePorts Function.injective_id comparePorts_inj b
  rw [hb3,hb4] at he hcmp
  refine ⟨(7*(d.stacks 0).length+5)+((7*(d.stacks 1).length+5)+
    (10*max (d.stacks 0).length (d.stacks 1).length+6)),e,
    ha.seq (hb.seq he),?_,?_,hcmp⟩
  · have hm := max_le (show (d.stacks 0).length ≤ (d.stacks 0).length+(d.stacks 1).length by omega)
      (show (d.stacks 1).length ≤ (d.stacks 0).length+(d.stacks 1).length by omega)
    omega
  · funext i
    by_cases hi : i = 3
    · subst i
      exact (hempty 0).trans h3.symm
    by_cases hj : i = 4
    · subst i
      exact (hempty 1).trans h4.symm
    have hf : ¬ ∃ j, comparePorts j = i := by
      rintro ⟨j,hj'⟩
      fin_cases j
      · exact hi hj'.symm
      · exact hj hj'.symm
    rw [hframe i hf]
    simp [b,a,ArithmeticCalls.afterCopy,hi,hj]

def compare : Code := liftCommand compareLocal 0 0 lowRegs id

theorem compare_eval (d : Data) (hr : ready d) :
    ∃ (t : Nat) (e : Data), Eval compare t d e ∧
      t ≤ 17*((d.stacks 0).length+(d.stacks 1).length)+17 ∧
      e.stacks = d.stacks ∧
      (e.regs 0 = true ↔ BinaryArithmetic.toNat (d.stacks 0) < BinaryArithmetic.toNat (d.stacks 1)) ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  let a := projectState lowRegs id d
  obtain ⟨t,b,he,ht,hs,hcmp⟩ :=
    compareLocal_eval a (hr 3 (by decide)) (hr 4 (by decide)) (hr 5 (by decide))
  let e := embedState lowRegs id d b
  have he' : Eval compare (t+1) d e :=
    eval_liftCommand_from_state compareLocal 0 0 lowRegs id d
      (Fin.castAdd_injective 8 6) Function.injective_id he
  refine ⟨t+1,e,he',by exact Nat.add_le_add_right ht 1,?_,?_,?_,?_⟩
  · funext i
    exact (embedState_stack lowRegs id d b Function.injective_id i).trans (congrFun hs i)
  · have h := embedState_register lowRegs id d b (Fin.castAdd_injective 8 6) 0
    change e.regs 0 = b.regs 0 at h
    rw [h]
    exact hcmp
  · exact embedState_register_frame lowRegs id d b 8 (by decide)
  · exact embedState_register_frame lowRegs id d b 9 (by decide)

def subtractionPorts (reverse : Bool) : Fin 8 → Fin 8 :=
  if reverse then ![1,0,2,3,4,5,6,7] else id

theorem subtractionPorts_inj (reverse : Bool) :
    Function.Injective (subtractionPorts reverse) := by
  cases reverse <;> decide

def subtract (reverse : Bool) : Code :=
  .call (ProgramLinking.liftProgram SaturatingSubtractionProgram.program
    lowRegs (subtractionPorts reverse))

/-- Run the actual subtraction with either operand order. It preserves
both source magnitudes, produces a raw unsigned difference and restores
all work stacks. Canonical normalization is charged separately. -/
theorem subtract_eval (reverse : Bool) (d : Data) (hr : ready d) :
    ∃ (t : Nat) (e : Data) (w : List Bool), Eval (subtract reverse) t d e ∧
      t ≤ 100*((d.stacks 0).length+(d.stacks 1).length+1) ∧
      BinaryArithmetic.toNat w = (if reverse then
        BinaryArithmetic.toNat (d.stacks 1)-BinaryArithmetic.toNat (d.stacks 0)
        else BinaryArithmetic.toNat (d.stacks 0)-BinaryArithmetic.toNat (d.stacks 1)) ∧
      w.length ≤ (d.stacks 0).length+(d.stacks 1).length ∧
      e.stacks = Function.update d.stacks 2 w ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  let ports := subtractionPorts reverse
  let xs := d.stacks (ports 0)
  let ys := d.stacks (ports 1)
  let a := SaturatingSubtractionProgram.state (d.regs ∘ lowRegs) xs ys []
  have hp := subtractionPorts_inj reverse
  have ha : projectState lowRegs ports d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      cases reverse <;> fin_cases i <;>
        simp [a,xs,ys,ports,subtractionPorts,projectState,Function.comp_def]
        <;> first | rfl | exact hr _ (by decide)
  obtain ⟨w,⟨t,ht,htrace⟩,hv,hl⟩ :=
    SaturatingSubtractionProgram.program_runs (d.regs ∘ lowRegs) xs ys
  let b := SaturatingSubtractionProgram.state (fun _ => false) xs ys w
  let e := embedState lowRegs ports d b
  have he : Eval (subtract reverse) t d e := by
    apply eval_call_from_state SaturatingSubtractionProgram.program lowRegs ports d
      (Fin.castAdd_injective 8 6) hp
    rw [ha]
    exact htrace
  refine ⟨t,e,w,he,?_,?_,?_,?_,?_,?_⟩
  · cases reverse <;> simp [xs,ys,ports,subtractionPorts,Nat.add_comm] at ht ⊢ <;> exact ht
  · cases reverse <;> simpa [xs,ys,ports,subtractionPorts] using hv
  · cases reverse <;> simpa [xs,ys,ports,subtractionPorts,Nat.add_comm] using hl
  · funext i
    cases reverse <;> fin_cases i
    all_goals
      first
      | exact (embedState_stack lowRegs ports d b hp 0)
      | exact (embedState_stack lowRegs ports d b hp 1)
      | exact (embedState_stack lowRegs ports d b hp 2)
      | (have h := embedState_stack lowRegs ports d b hp 3; exact h.trans (hr _ (by decide)).symm)
      | (have h := embedState_stack lowRegs ports d b hp 4; exact h.trans (hr _ (by decide)).symm)
      | (have h := embedState_stack lowRegs ports d b hp 5; exact h.trans (hr _ (by decide)).symm)
      | (have h := embedState_stack lowRegs ports d b hp 6; exact h.trans (hr _ (by decide)).symm)
      | (have h := embedState_stack lowRegs ports d b hp 7; exact h.trans (hr _ (by decide)).symm)
  · exact embedState_register_frame lowRegs ports d b 8 (by decide)
  · exact embedState_register_frame lowRegs ports d b 9 (by decide)

def addMagnitude : Code := liftCommand (ArithmeticCalls.addAt arithmeticPorts) 0 2 lowRegs id

theorem addMagnitude_eval (d : Data) (hr : ready d) :
    ∃ (t : Nat) (e : Data) (w : List Bool), Eval addMagnitude t d e ∧
      t ≤ 100*((d.stacks 0).length+(d.stacks 1).length+1)^2+1 ∧
      BinaryArithmetic.toNat w = BinaryArithmetic.toNat (d.stacks 0)+BinaryArithmetic.toNat (d.stacks 1) ∧
      w.length ≤ (d.stacks 0).length+(d.stacks 1).length+1 ∧
      e.stacks = Function.update d.stacks 2 w ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  let a := projectState lowRegs id d
  have hvalid : ArithmeticCalls.Valid arithmeticPorts a := by
    refine ⟨hr 2 (by decide),?_⟩
    intro i
    fin_cases i <;> exact hr _ (by decide)
  obtain ⟨t,rf,w,he,hv,hl,ht⟩ := ArithmeticCalls.addAt_eval arithmeticPorts a hvalid
  let b : Local := ⟨rf,Function.update a.stacks arithmeticPorts.out w⟩
  let e := embedState lowRegs id d b
  have he' : Eval addMagnitude (t+1) d e :=
    eval_liftCommand_from_state (ArithmeticCalls.addAt arithmeticPorts) 0 2 lowRegs id d
      (Fin.castAdd_injective 8 6) Function.injective_id he
  exact ⟨t+1,e,w,he',Nat.add_le_add_right ht 1,hv,hl,
    funext (fun i => embedState_stack lowRegs id d b Function.injective_id i),
    embedState_register_frame lowRegs id d b 8 (by decide),
    embedState_register_frame lowRegs id d b 9 (by decide)⟩

/-- Same signs select addition. Otherwise the measured comparison selects
the magnitude subtraction order and the sign of the larger magnitude.
Zero is permitted to have either sign at this raw boundary; the canonical
writer must normalize it before emitting the coefficient record. -/
def opposite : Code :=
  .seq compare (.ite 0
    (.seq (subtract true) (atom (.copy 10 9)))
    (.seq (subtract false) (atom (.copy 10 8))))

def rawCommand : Code :=
  .seq (atom (.bxor 10 8 9)) (.ite 10 opposite
    (.seq addMagnitude (atom (.copy 10 8))))

theorem copySign_eval (d : Data) (r : Fin 14) :
    Eval (atom (.copy 10 r)) 1 d
      ⟨Function.update d.regs 10 (d.regs r),d.stacks⟩ := by
  exact Eval.base (StructuredProgram.Eval.atom _ d)

/-- The first actual sign branch, not an external choice, selects the
appropriate arithmetic. This is the signed addition needed by insertion. -/
theorem rawCommand_eval (d : Data) (hr : ready d) :
    ∃ (t : Nat) (e : Data) (w : List Bool), Eval rawCommand t d e ∧
      t ≤ 100*((d.stacks 0).length+(d.stacks 1).length+1)^2+
        117*((d.stacks 0).length+(d.stacks 1).length+1)+25 ∧
      e.stacks = Function.update d.stacks 2 w ∧
      w.length ≤ (d.stacks 0).length+(d.stacks 1).length+1 ∧
      signedValue (e.regs 10) w =
        signedValue (d.regs 8) (d.stacks 0)+signedValue (d.regs 9) (d.stacks 1) ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  let a : Data := ⟨Function.update d.regs 10 (d.regs 8 ^^ d.regs 9),d.stacks⟩
  have hstart : Eval (atom (.bxor 10 8 9)) 1 d a := Eval.base (StructuredProgram.Eval.atom _ d)
  have ha : ready a := hr
  have ha8 : a.regs 8 = d.regs 8 := by simp [a]
  have ha9 : a.regs 9 = d.regs 9 := by simp [a]
  by_cases hsign : d.regs 8 = d.regs 9
  · have htest : a.regs 10 = false := by simp [a,hsign]
    obtain ⟨t,b,w,hb,ht,hv,hl,hs,h8,h9⟩ := addMagnitude_eval a ha
    let e : Data := ⟨Function.update b.regs 10 (b.regs 8),b.stacks⟩
    have he : Eval rawCommand (1+(t+1+1)) d e :=
      hstart.seq (Eval.ite_false htest (hb.seq (copySign_eval b 8)))
    refine ⟨_,e,w,he,?_,hs,hl,?_,?_,?_⟩
    · change t ≤ 100*((d.stacks 0).length+(d.stacks 1).length+1)^2+1 at ht
      omega
    · change BinaryArithmetic.toNat w = BinaryArithmetic.toNat (d.stacks 0)+BinaryArithmetic.toNat (d.stacks 1) at hv
      simp only [e,Function.update_self,h8,ha8,signedValue,hv,← hsign,Nat.cast_add]
      cases h8' : d.regs 8 <;> simp [h8'] <;> ring
    · simp [e,h8,ha8]
    · simp [e,h9,ha9]
  · have htest : a.regs 10 = true := by
      cases h8 : d.regs 8 <;> cases h9 : d.regs 9 <;> simp_all [a]
    obtain ⟨u,b,hb,hu,hbs,hcmp,hb8,hb9⟩ := compare_eval a ha
    have hbr : ready b := by intro i hi; rw [hbs]; exact hr i hi
    cases hlt : b.regs 0
    · have hle : BinaryArithmetic.toNat (d.stacks 1) ≤ BinaryArithmetic.toNat (d.stacks 0) := by
        apply Nat.le_of_not_gt
        intro h
        have hh := hcmp.mpr h
        rw [hlt] at hh
        cases hh
      obtain ⟨v,c,w,hc,hv,hval,hl,hs,hc8,hc9⟩ := subtract_eval false b hbr
      let e : Data := ⟨Function.update c.regs 10 (c.regs 8),c.stacks⟩
      have hrun : Eval opposite (u+(v+1+1)) a e :=
        hb.seq (Eval.ite_false hlt (hc.seq (copySign_eval c 8)))
      refine ⟨1+(u+(v+1+1)+1),e,w,hstart.seq (Eval.ite_true htest hrun),?_,?_,?_,?_,?_,?_⟩
      · rw [hbs] at hv
        change _ ≤ 100*((d.stacks 0).length+(d.stacks 1).length+1) at hv
        change _ ≤ 17*((d.stacks 0).length+(d.stacks 1).length)+17 at hu
        omega
      · rw [hs,hbs]; rfl
      · rw [hbs] at hl
        exact Nat.le_trans hl (Nat.le_succ _)
      · rw [hbs] at hval
        simp only [Bool.false_eq_true,if_false] at hval
        change BinaryArithmetic.toNat w = BinaryArithmetic.toNat (d.stacks 0)-BinaryArithmetic.toNat (d.stacks 1) at hval
        simp only [e,Function.update_self,hc8,hb8,ha8,signedValue,hval,Int.ofNat_sub hle]
        cases h8 : d.regs 8 <;> cases h9 : d.regs 9 <;> simp_all <;> omega
      · simp [e,hc8,hb8,ha8]
      · simp [e,hc9,hb9,ha9]
    · have hle : BinaryArithmetic.toNat (d.stacks 0) ≤ BinaryArithmetic.toNat (d.stacks 1) :=
        Nat.le_of_lt (hcmp.mp hlt)
      obtain ⟨v,c,w,hc,hv,hval,hl,hs,hc8,hc9⟩ := subtract_eval true b hbr
      let e : Data := ⟨Function.update c.regs 10 (c.regs 9),c.stacks⟩
      have hrun : Eval opposite (u+(v+1+1)) a e :=
        hb.seq (Eval.ite_true hlt (hc.seq (copySign_eval c 9)))
      refine ⟨1+(u+(v+1+1)+1),e,w,hstart.seq (Eval.ite_true htest hrun),?_,?_,?_,?_,?_,?_⟩
      · rw [hbs] at hv
        change _ ≤ 100*((d.stacks 0).length+(d.stacks 1).length+1) at hv
        change _ ≤ 17*((d.stacks 0).length+(d.stacks 1).length)+17 at hu
        omega
      · rw [hs,hbs]; rfl
      · rw [hbs] at hl
        exact Nat.le_trans hl (Nat.le_succ _)
      · rw [hbs] at hval
        simp only [if_true] at hval
        change BinaryArithmetic.toNat w = BinaryArithmetic.toNat (d.stacks 1)-BinaryArithmetic.toNat (d.stacks 0) at hval
        simp only [e,Function.update_self,hc9,hb9,ha9,signedValue,hval,Int.ofNat_sub hle]
        cases h8 : d.regs 8 <;> cases h9 : d.regs 9 <;> simp_all <;> omega
      · simp [e,hc8,hb8,ha8]
      · simp [e,hc9,hb9,ha9]

#print axioms compareLocal_eval
#print axioms compare_eval
#print axioms subtract_eval
#print axioms addMagnitude_eval
#print axioms rawCommand_eval
end GIR.Complexity.ProducerCoefficientAddition
