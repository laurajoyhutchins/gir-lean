import GIR.Complexity.Machine.UnusedHeaderMachine
import GIR.Complexity.Machine.MultiplicityMachine
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.CountModel

/-! Physical cancellation and multiplicity shift, independently of the
semantic source of the used-variable markers. The ambient unary header
and unary used count are consumed by the same two fixed programs; the
remaining count is shifted in place. No arithmetic oracle is called. -/
namespace GIR.Complexity.MeasuredMultiplicityCore
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls

abbrev Data := StructuredProgram.State 4 3
abbrev Code := Cmd 4 3

private def cancelRegs : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
private def cancelPorts : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
private def shiftPorts : Fin 2 ↪ Fin 3 where
  toFun := ![0,2]
  inj' := by decide

def cancel : Code := .call (ProgramLinking.liftProgram UnusedHeaderMachine.program
  cancelRegs cancelPorts)

def shift : Code := .call (ProgramLinking.liftProgram MultiplicityMachine.program
  (Equiv.refl (Fin 4)).toEmbedding shiftPorts)

def command : Code := .seq cancel shift

private theorem zeros_decode (u : Nat) (w : List Bool) :
    Nat.ofDigits 2 ((List.replicate u false ++ w).map Bool.toNat) =
      2^u * Nat.ofDigits 2 (w.map Bool.toNat) := by
  induction u with
  | zero => simp
  | succ u ih =>
    simp only [List.replicate_succ,List.cons_append,List.map_cons,Bool.toNat_false,
      Nat.ofDigits_cons, Nat.zero_add, ih]
    rw [Nat.pow_succ]
    ac_rfl

/-- The physical shift of a canonical word is exactly the canonical
binary representation of the restored count, including the zero case. -/
theorem shifted_word (u c : Nat) :
    (if binaryNat c == [false] then binaryNat c
      else List.replicate u false ++ binaryNat c) = binaryNat (2^u*c) := by
  by_cases hc : c = 0
  · simp [hc]
  have hne : binaryNat c ≠ [false] := by
    intro h
    exact hc (binaryNat_injective (h.trans binaryNat_zero.symm))
  have hflag : (binaryNat c == [false]) = false := by
    cases h : binaryNat c == [false] with
    | false => rfl
    | true => exact False.elim (hne (beq_iff_eq.mp h))
  simp only [hflag,Bool.false_eq_true,ite_false]
  apply eq_binaryNat_of_decode
  · rw [zeros_decode,binaryNat_decode]
  · obtain ⟨xs,hxs⟩ := binaryNat_eq_append_true hc
    exact Or.inr ⟨List.replicate u false ++ xs, by rw [hxs,List.append_assoc]⟩

/-- Actual linked execution for all canonical reduced counts and all
admissible used counts. The bound includes both programs' termination
steps. The two source suffixes are retained exactly. -/
theorem execution (n used c : Nat) (d : Data) (a b : List Bool)
    (hu : used ≤ n)
    (ha : d.stacks 0 = List.replicate n true ++ false :: a)
    (hb : d.stacks 1 = List.replicate used true ++ false :: b)
    (hc : d.stacks 2 = binaryNat c) :
    ∃ t e, t ≤ 6*n+14 ∧ Eval command t d e ∧
      e.stacks 0 = a ∧ e.stacks 1 = b ∧
      e.stacks 2 = binaryNat (2^(n-used)*c) := by
  let p := projectState cancelRegs cancelPorts d
  obtain ⟨q, hq, hhalt, hheader, hmarkers, _⟩ :=
    UnusedHeaderMachine.program_runs n used
      (p.withPC (some UnusedHeaderMachine.program.entry)) a b hu rfl ha hb
  let q' := StructuredProgram.State.ofCfg q
  have htrace : Trace UnusedHeaderMachine.program (6*used+6)
      (p.withPC (some UnusedHeaderMachine.program.entry)) (q'.withPC none) := by
    have heq : q'.withPC none = q := by
      cases q
      simp_all [q', StructuredProgram.State.ofCfg, StructuredProgram.State.withPC]
    rw [heq]
    exact hq
  let m := embedState cancelRegs cancelPorts d q'
  have hec : Eval cancel (6*used+6) d m :=
    eval_call_from_state UnusedHeaderMachine.program cancelRegs cancelPorts d
      cancelRegs.injective cancelPorts.injective htrace
  have hm0 : m.stacks 0 = List.replicate (n-used) true ++ false :: a :=
    (embedState_stack cancelRegs cancelPorts d q' cancelPorts.injective 0).trans hheader
  have hm1 : m.stacks 1 = b :=
    (embedState_stack cancelRegs cancelPorts d q' cancelPorts.injective 1).trans hmarkers
  have hm2 : m.stacks 2 = binaryNat c :=
    (embedState_stack_frame cancelRegs cancelPorts d q' 2 (by decide)).trans hc
  let regs := (Equiv.refl (Fin 4)).toEmbedding
  let s := projectState regs shiftPorts m
  obtain ⟨z,hz,hzhalt,hz0,hz2,_⟩ :=
    MultiplicityMachine.program_runs (n-used)
      (s.withPC (some MultiplicityMachine.program.entry)) (binaryNat c) a rfl hm0 hm2
      (binaryNat_ne_nil c)
  let z' := StructuredProgram.State.ofCfg z
  have hzt : Trace MultiplicityMachine.program
      (8+(n-used)*(if binaryNat c == [false] then 4 else 6))
      (s.withPC (some MultiplicityMachine.program.entry)) (z'.withPC none) := by
    have heq : z'.withPC none = z := by
      cases z
      simp_all [z', StructuredProgram.State.ofCfg, StructuredProgram.State.withPC]
    rw [heq]
    exact hz
  let e := embedState regs shiftPorts m z'
  have hes : Eval shift (8+(n-used)*(if binaryNat c == [false] then 4 else 6)) m e :=
    eval_call_from_state MultiplicityMachine.program regs shiftPorts m
      regs.injective shiftPorts.injective hzt
  refine ⟨_,e,?_,hec.seq hes,?_,?_,?_⟩
  · cases binaryNat c == [false] <;> simp <;> omega
  · exact (embedState_stack regs shiftPorts m z' shiftPorts.injective 0).trans hz0
  · exact (embedState_stack_frame regs shiftPorts m z' 1 (by decide)).trans hm1
  · exact (embedState_stack regs shiftPorts m z' shiftPorts.injective 1).trans
      (hz2.trans (shifted_word (n-used) c))

#print axioms shifted_word
#print axioms execution
end GIR.Complexity.MeasuredMultiplicityCore
