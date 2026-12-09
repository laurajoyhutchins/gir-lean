import GIR.Complexity.Machine.BinomialMachineStep
import GIR.Complexity.Asymptotics.BinomialResetBudget
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.CanonicalWordProgram

/-! Reuse the existing finite normalization program and source-preserving
stack routines. Replace the two live arithmetic words, clear stage
outputs and leave all work ports empty. Factor and divisor advance is
a separate operation, not implicit in this reset. -/
namespace GIR.Complexity.BinomialMachineStep
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic GIR.RobustRetrieval
open GIR.Complexity.BinomialStepBoundary

def normRegs : Fin 3 ↪ Fin 8 where
  toFun := ![0,1,2]
  inj' := by decide

def coefficientPorts : Fin 3 ↪ Fin 15 where
  toFun := ![8,10,11]
  inj' := by decide

def sumPorts : Fin 3 ↪ Fin 15 where
  toFun := ![9,10,11]
  inj' := by decide

def normalizeAt (ports : Fin 3 ↪ Fin 15) : Code :=
  .call (ProgramLinking.liftProgram CanonicalWordProgram.normalizeUnsignedProgram normRegs ports)

/-- The actual normalizer changes only the selected word; the two scratch
ports are restored and the unrelated stacks are framed. -/
theorem normalizeAt_eval (ports : Fin 3 ↪ Fin 15) (d : Data)
    (h1 : d.stacks (ports 1) = []) (h2 : d.stacks (ports 2) = []) :
    ∃ t rf, t ≤ 17*(d.stacks (ports 0)).length+29 ∧
      Eval (normalizeAt ports) t d
        ⟨rf,Function.update d.stacks (ports 0) (binaryNat (toNat (d.stacks (ports 0))))⟩ := by
  let w := d.stacks (ports 0)
  let source := CanonicalWordProgram.state (d.regs ∘ normRegs) w []
  let final := CanonicalWordProgram.state CanonicalWordProgram.zeroRegs
    (binaryNat (CounterPrograms.value w)) []
  obtain ⟨t,ht,he⟩ := CanonicalWordProgram.normalizeUnsigned_call normRegs ports d
    (d.regs ∘ normRegs) w
  change Eval (normalizeAt ports) t (embedState normRegs ports d source)
    (embedState normRegs ports d final) at he
  have hstart : embedState normRegs ports d source = d := by
    apply embedState_eq_of_ports normRegs ports d d source normRegs.injective ports.injective
    · intro i; rfl
    · intro i hi; rfl
    · intro i
      fin_cases i
      · rfl
      · exact h1
      · exact h2
    · intro i hi; rfl
  let rf := (embedState normRegs ports d final).regs
  have hend : embedState normRegs ports d final =
      (⟨rf,Function.update d.stacks (ports 0) (binaryNat (toNat w))⟩ : Data) := by
    apply embedState_eq_of_ports normRegs ports d _ final normRegs.injective ports.injective
    · intro i; exact embedState_register normRegs ports d final normRegs.injective i
    · intro i hi; exact embedState_register_frame normRegs ports d final i hi
    · intro i
      fin_cases i <;> simp [final,CanonicalWordProgram.state,CounterPrograms.value_eq_toNat,
        ports.injective.eq_iff,h1,h2]
    · intro i hi
      have hn : i ≠ ports 0 := fun h => hi ⟨0,h.symm⟩
      simp [hn]
  rw [hstart,hend] at he
  exact ⟨t,rf,ht,he⟩

def clearAt (p : Fin 15) : Code := .call (StackRoutines.clearProgram p 0 1)
def cleared (p : Fin 15) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none,StackRoutines.clearStacks p d.stacks⟩

theorem clearAt_eval (p : Fin 15) (d : Data) :
    Eval (clearAt p) (2*(d.stacks p).length+3) d (cleared p d) :=
  .call _ (ListRegisterProgram.clear_run p 0 1 d.regs d.stacks)

def replaceAt (src dst tmp : Fin 15) : Code :=
  .seq (clearAt dst) (.seq (ArithmeticCalls.copyAt src dst tmp) (clearAt src))

/-- Clear the former value, copy the new value in its original orientation,
and clear the staging source. The copy scratch is restored. -/
theorem replaceAt_eval (src dst tmp : Fin 15) (d : Data)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst)
    (htmp : d.stacks tmp = []) :
    Eval (replaceAt src dst tmp) (2*(d.stacks dst).length+9*(d.stacks src).length+11) d
      ⟨readRegs d.regs 0 1 none,
        Function.update (Function.update d.stacks dst (d.stacks src)) src []⟩ := by
  let a := cleared dst d
  let b := ArithmeticCalls.afterCopy src dst a
  have ha := clearAt_eval dst d
  have hb := ArithmeticCalls.copyAt_eval src dst tmp a hsd hst htd
    (by simp [a,cleared]) (by simp [a,cleared,htd,htmp])
  have hbSrc : a.stacks src = d.stacks src := by simp [a,cleared,hsd]
  have hc := clearAt_eval src b
  have hcSrc : b.stacks src = d.stacks src := by
    simp [b,ArithmeticCalls.afterCopy,hsd,hbSrc]
  have hf : cleared src b =
      (⟨readRegs d.regs 0 1 none,
        Function.update (Function.update d.stacks dst (d.stacks src)) src []⟩ : Data) := by
    apply congrArg₂ StructuredProgram.State.mk
    · simp [cleared,b,ArithmeticCalls.afterCopy,a,StackRoutines.readRegs_reset]
    · funext i
      by_cases hi : i = src
      · subst i; simp [cleared]
      · by_cases hj : i = dst
        · subst i
          simp [cleared,b,ArithmeticCalls.afterCopy,hsd,Ne.symm hsd,hbSrc]
        · simp [cleared,b,ArithmeticCalls.afterCopy,a,hi,hj]
  rw [hbSrc] at hb
  rw [hcSrc,hf] at hc
  have he := Eval.seq ha (Eval.seq hb hc)
  rw [show 2*(d.stacks dst).length+9*(d.stacks src).length+11 =
    2*(d.stacks dst).length+3+(7*(d.stacks src).length+5+(2*(d.stacks src).length+3)) by omega]
  exact he

def reset : Code := .seq (normalizeAt coefficientPorts)
  (.seq (normalizeAt sumPorts) (.seq (replaceAt 8 0 10) (replaceAt 9 2 10)))

/-- Return both canonical words to their persistent ports, preserving the
factor and divisor and restoring every stage output to its empty state. -/
theorem reset_eval (regs : Fin 8 → Bool) (c f a q s : List Bool) (y : Nat) :
    ∃ t rf, t ≤ resetBudget c.length a.length q.length s.length
        (binaryNat (toNat q)).length (binaryNat (toNat s)).length ∧
      Eval reset t (state regs c f a y [] [] q s)
        (state rf (binaryNat (toNat q)) f (binaryNat (toNat s)) y [] [] [] []) := by
  let d := state regs c f a y [] [] q s
  let q' := binaryNat (toNat q)
  let s' := binaryNat (toNat s)
  obtain ⟨tq,rq,hqt,hq⟩ := normalizeAt_eval coefficientPorts d rfl rfl
  let d₁ := state rq c f a y [] [] q' s
  have h₁ : (⟨rq,Function.update d.stacks (coefficientPorts 0)
      (binaryNat (toNat (d.stacks (coefficientPorts 0))))⟩ : Data) = d₁ := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i; fin_cases i <;> rfl
  rw [h₁] at hq
  obtain ⟨ts,rs,hst,hs⟩ := normalizeAt_eval sumPorts d₁ rfl rfl
  let d₂ := state rs c f a y [] [] q' s'
  have h₂ : (⟨rs,Function.update d₁.stacks (sumPorts 0)
      (binaryNat (toNat (d₁.stacks (sumPorts 0))))⟩ : Data) = d₂ := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i; fin_cases i <;> rfl
  rw [h₂] at hs
  have hrq := replaceAt_eval 8 0 10 d₂ (by decide) (by decide) (by decide) rfl
  let d₃ := state (readRegs rs 0 1 none) q' f a y [] [] [] s'
  have h₃ : (⟨readRegs d₂.regs 0 1 none,
      Function.update (Function.update d₂.stacks 0 (d₂.stacks 8)) 8 []⟩ : Data) = d₃ := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i; fin_cases i <;> rfl
  rw [h₃] at hrq
  have hrs := replaceAt_eval 9 2 10 d₃ (by decide) (by decide) (by decide) rfl
  let rf := readRegs d₃.regs 0 1 none
  have h₄ : (⟨rf,Function.update (Function.update d₃.stacks 2 (d₃.stacks 9)) 9 []⟩ : Data) =
      state rf q' f s' y [] [] [] [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i; fin_cases i <;> rfl
  rw [h₄] at hrs
  have hqt' : tq ≤ 17*q.length+29 := hqt
  have hst' : ts ≤ 17*s.length+29 := hst
  refine ⟨tq+(ts+((2*c.length+9*q'.length+11)+(2*a.length+9*s'.length+11))),rf,?_,?_⟩
  · unfold resetBudget; dsimp [q',s']; omega
  · exact .seq hq (.seq hs (.seq hrq hrs))

/-- Canonical words match the numeric invariant. In-range values are
bounded by the same original n+1-bit envelope, including zero. -/
theorem canonical_next (n j : Nat) (q s : List Bool)
    (hq : toNat q = (statsRun n (j+1)).1)
    (hs : toNat s = (statsRun n (j+1)).2) :
    BinomialWord.valid n (j+1) ⟨binaryNat (toNat q),binaryNat (toNat s)⟩ := by
  have hv (v : Nat) : toNat (binaryNat v) = v := by
    rw [← CounterPrograms.value_eq_toNat,← CanonicalWordProgram.ofDigits_eq_value,binaryNat_decode]
  have hqb : toNat q ≤ 2^n := by rw [hq]; exact (statsRun_bounds n (j+1)).1
  have hsb : toNat s ≤ 2^n := by rw [hs]; exact (statsRun_bounds n (j+1)).2
  exact ⟨(hv _).trans hq,(hv _).trans hs,binaryNat_length_le hqb,binaryNat_length_le hsb⟩

def updateCommand : Code := .seq command reset

/-- One preloaded update, followed by an actual normalized reusable state.
Factor and divisor are intentionally unchanged. The outer loop must
advance them explicitly before invoking this command again. -/
theorem updateCommand_eval (regs : Fin 8 → Bool) (n j : Nat) (c f a : List Bool)
    (hj : j < n) (hc : BinomialWord.valid n j ⟨c,a⟩)
    (hf : toNat f = n-j) (hfw : f.length ≤ n+1) :
    ∃ t rf c' a', t ≤ 2300*(n+2)^2 ∧
      Eval updateCommand t (state regs c f a (j+1) [] [] [] [])
        (state rf c' f a' (j+1) [] [] [] []) ∧
      BinomialWord.valid n (j+1) ⟨c',a'⟩ := by
  obtain ⟨t,rt,q,s,he,hq,hs,_,hqw,hsw,ht⟩ := command_eval regs n j c f a hj hc hf hfw
  obtain ⟨u,rf,hu,hr⟩ := reset_eval rt c f a q s (j+1)
  have hv := canonical_next n j q s hq hs
  have hreset := resetBudget_bound (n+1) c.length a.length q.length s.length
    (binaryNat (toNat q)).length (binaryNat (toNat s)).length
    hc.2.2.1 hc.2.2.2 hqw hsw hv.2.2.1 hv.2.2.2
  have hb := step_reset_bound (n+1)
  refine ⟨t+u,rf,_,_,?_,.seq he hr,hv⟩
  rw [show n+1+1 = n+2 by omega] at hb
  omega

#print axioms normalizeAt_eval
#print axioms clearAt_eval
#print axioms replaceAt_eval
#print axioms reset_eval
#print axioms canonical_next
#print axioms updateCommand_eval
end GIR.Complexity.BinomialMachineStep
