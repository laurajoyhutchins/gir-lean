import GIR.Complexity.FinalizationBudget
import GIR.Complexity.MultiplicityWord
import GIR.Complexity.MultiplicityMachine
import GIR.Complexity.UnusedHeaderMachine
import OAI.Algorithms.SubexponentialSAT.SaturatingSubtractionProgram
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.CanonicalWordProgram
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! A fixed finalizer with preloaded operands and unary headers.
The signed buckets occupy ports 0 and 1; port 2 is the output.
Ports 3..7 are scratch, port 8 is the ambient header, and port 9 is
the distinct-used header. Calls are actual relocated instruction tables.
The nonnegative-total premise is essential to the signed interpretation.
No geographic correctness, marker generation, or DFS relocation is assumed
proved here. -/
namespace GIR.Complexity.SignedFinalizer
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls

abbrev Data := State 8 10
abbrev Code := Cmd 8 10

abbrev subPorts : Fin 8 → Fin 10 := ![0,1,2,3,4,5,6,7]
abbrev reg3 : Fin 3 → Fin 8 := ![0,1,2]
abbrev reg4 : Fin 4 → Fin 8 := ![0,1,2,3]
abbrev normPorts : Fin 3 → Fin 10 := ![2,3,4]
abbrev cancelPorts : Fin 2 → Fin 10 := ![8,9]
abbrev shiftPorts : Fin 2 → Fin 10 := ![8,2]

theorem subPorts_injective : Function.Injective subPorts := by decide
theorem reg3_injective : Function.Injective reg3 := by decide
theorem reg4_injective : Function.Injective reg4 := by decide
theorem normPorts_injective : Function.Injective normPorts := by decide
theorem cancelPorts_injective : Function.Injective cancelPorts := by decide
theorem shiftPorts_injective : Function.Injective shiftPorts := by decide

def subtract : Code :=
  .call (ProgramLinking.liftProgram SaturatingSubtractionProgram.program id subPorts)
def normalize : Code :=
  .call (ProgramLinking.liftProgram CanonicalWordProgram.normalizeUnsignedProgram reg3 normPorts)
def cancel : Code :=
  .call (ProgramLinking.liftProgram UnusedHeaderMachine.program reg3 cancelPorts)
def shift : Code :=
  .call (ProgramLinking.liftProgram MultiplicityMachine.program reg4 shiftPorts)

def command : Code := .seq subtract (.seq normalize (.seq cancel shift))
def program := compiled command 0 2

def state (regs : Fin 8 → Bool) (p q w ambient used : List Bool) : Data :=
  ⟨regs, ![p,q,w,[],[],[],[],[],ambient,used]⟩

private theorem sub_frame (regs : Fin 8 → Bool)
    (p q ambient used w : List Bool) :
    embedState id subPorts (state regs p q [] ambient used)
      (SaturatingSubtractionProgram.state (fun _ => false) p q w) =
        state (fun _ => false) p q w ambient used := by
  apply embedState_eq_of_ports id subPorts _ _ _ Function.injective_id subPorts_injective
  · intro i; rfl
  · intro i hi; exact (hi ⟨i,rfl⟩).elim
  · intro i; fin_cases i <;> rfl
  · intro i hi
    fin_cases i <;> first
      | rfl
      | exact (hi ⟨2,by decide⟩).elim

theorem subtract_eval (regs : Fin 8 → Bool) (p q ambient used : List Bool) :
    ∃ t w, t ≤ 100*(p.length+q.length+1) ∧
      Eval subtract t (state regs p q [] ambient used)
        (state (fun _ => false) p q w ambient used) ∧
      BinaryArithmetic.toNat w = BinaryArithmetic.toNat p - BinaryArithmetic.toNat q ∧
      w.length ≤ p.length+q.length := by
  obtain ⟨w,⟨t,ht,hr⟩,hv,hl⟩ :=
    SaturatingSubtractionProgram.program_runs regs p q
  let d := state regs p q [] ambient used
  have hp : projectState id subPorts d = SaturatingSubtractionProgram.state regs p q [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  have hcall := eval_call_from_state SaturatingSubtractionProgram.program id subPorts d
    Function.injective_id subPorts_injective (by simpa only [hp] using hr)
  change Eval subtract t d
    (embedState id subPorts d (SaturatingSubtractionProgram.state (fun _ => false) p q w)) at hcall
  rw [show d = state regs p q [] ambient used from rfl, sub_frame] at hcall
  exact ⟨t,w,ht,hcall,hv,hl⟩

private theorem norm_frame (p q w out ambient used : List Bool) :
    embedState reg3 normPorts (state (fun _ => false) p q w ambient used)
      (CanonicalWordProgram.state CanonicalWordProgram.zeroRegs out []) =
        state (fun _ => false) p q out ambient used := by
  apply embedState_eq_of_ports reg3 normPorts _ _ _ reg3_injective normPorts_injective
  · intro i; fin_cases i <;> rfl
  · intro i _; rfl
  · intro i; fin_cases i <;> rfl
  · intro i hi
    fin_cases i <;> first
      | rfl
      | exact (hi ⟨0,by decide⟩).elim

theorem normalize_eval (p q w ambient used : List Bool) :
    ∃ t, t ≤ 17*w.length+29 ∧
      Eval normalize t (state (fun _ => false) p q w ambient used)
        (state (fun _ => false) p q (binaryNat (BinaryArithmetic.toNat w)) ambient used) := by
  let d := state (fun _ => false) p q w ambient used
  obtain ⟨t,ht,he⟩ := CanonicalWordProgram.normalizeUnsigned_eval
    CanonicalWordProgram.zeroRegs w
  have hp : projectState reg3 normPorts d =
      CanonicalWordProgram.state CanonicalWordProgram.zeroRegs w [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  have hcall := eval_call_from_state CanonicalWordProgram.normalizeUnsignedProgram reg3 normPorts d
    reg3_injective normPorts_injective
    (by simpa only [hp,CanonicalWordProgram.normalizeUnsignedProgram] using
      compiled_halt_trace he 0 0)
  change Eval normalize (t+1) d
    (embedState reg3 normPorts d (CanonicalWordProgram.state CanonicalWordProgram.zeroRegs
      (binaryNat (CounterPrograms.value w)) [])) at hcall
  rw [show d = state (fun _ => false) p q w ambient used from rfl,norm_frame,
    CounterPrograms.value_eq_toNat] at hcall
  exact ⟨t+1,by omega,hcall⟩

theorem cancel_eval (n m : Nat) (d : Data) (a b : List Bool) (hm : m ≤ n)
    (ha : d.stacks 8 = List.replicate n true ++ false :: a)
    (hu : d.stacks 9 = List.replicate m true ++ false :: b) :
    ∃ e, Eval cancel (6*m+6) d e ∧
      e.stacks 8 = List.replicate (n-m) true ++ false :: a ∧
      e.stacks 9 = b ∧ e.stacks 2 = d.stacks 2 ∧ e.regs 2 = true := by
  let c := (projectState reg3 cancelPorts d).withPC (some UnusedHeaderMachine.program.entry)
  obtain ⟨z,ht,hhalt,h8,h9,hflag⟩ := UnusedHeaderMachine.program_runs n m c a b hm
    (by rfl) (by exact ha) (by exact hu)
  let localOut := StructuredProgram.State.ofCfg z
  have hz : localOut.withPC none = z := by cases z; simp_all [localOut,StructuredProgram.State.ofCfg]
  have hcall := eval_call_from_state UnusedHeaderMachine.program reg3 cancelPorts d
    reg3_injective cancelPorts_injective (by rw [hz]; exact ht)
  refine ⟨embedState reg3 cancelPorts d localOut,hcall,?_,?_,?_,?_⟩
  · exact (embedState_stack reg3 cancelPorts d localOut cancelPorts_injective 0).trans h8
  · exact (embedState_stack reg3 cancelPorts d localOut cancelPorts_injective 1).trans h9
  · apply embedState_stack_frame
    decide
  · exact (embedState_register reg3 cancelPorts d localOut reg3_injective 2).trans hflag

private theorem shifted_binaryNat (u c : Nat) :
    (if binaryNat c == [false] then binaryNat c else
      List.replicate u false ++ binaryNat c) = binaryNat (2^u*c) := by
  by_cases hc : c = 0
  · subst c; simp
  · have hn : binaryNat c ≠ [false] := by
      intro h
      have hd := binaryNat_decode c
      rw [h] at hd
      exact hc hd.symm
    have hb : (binaryNat c == [false]) = false := by simp [hn]
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply eq_binaryNat_of_decode
    · rw [CanonicalWordProgram.ofDigits_eq_value, CounterPrograms.value_eq_toNat,
        MultiplicityWord.zeros_value, ← CounterPrograms.value_eq_toNat,
        ← CanonicalWordProgram.ofDigits_eq_value, binaryNat_decode]
    · right
      obtain ⟨p,hp⟩ := binaryNat_eq_append_true hc
      exact ⟨List.replicate u false ++ p,by simp [hp,List.append_assoc]⟩

theorem shift_eval (u c : Nat) (d : Data) (a : List Bool)
    (ha : d.stacks 8 = List.replicate u true ++ false :: a)
    (hw : d.stacks 2 = binaryNat c) :
    ∃ t e, t ≤ 6*u+8 ∧ Eval shift t d e ∧
      e.stacks 8 = a ∧ e.stacks 2 = binaryNat (2^u*c) ∧ e.regs 1 = true := by
  let input := (projectState reg4 shiftPorts d).withPC (some MultiplicityMachine.program.entry)
  obtain ⟨z,⟨t,ht,htrace⟩,hhalt,h8,h2,hflag⟩ :=
    MultiplicityMachine.program_runs_linear u input (binaryNat c) a
      (by rfl) (by exact ha) (by exact hw) (binaryNat_ne_nil c)
  let localOut := StructuredProgram.State.ofCfg z
  have hz : localOut.withPC none = z := by cases z; simp_all [localOut,StructuredProgram.State.ofCfg]
  have hcall := eval_call_from_state MultiplicityMachine.program reg4 shiftPorts d
    reg4_injective shiftPorts_injective (by rw [hz]; exact htrace)
  refine ⟨t,embedState reg4 shiftPorts d localOut,ht,hcall,?_,?_,?_⟩
  · exact (embedState_stack reg4 shiftPorts d localOut shiftPorts_injective 0).trans h8
  · exact (embedState_stack reg4 shiftPorts d localOut shiftPorts_injective 1).trans
      (h2.trans (shifted_binaryNat u c))
  · exact (embedState_register reg4 shiftPorts d localOut reg4_injective 1).trans hflag

/-- A single command, not an addition of unconnected abstract receipts.
Both unary input headers are certified and preloaded. No call copies its
arguments: fixed injective maps relocate the instruction tables. -/
theorem command_eval (n m : Nat) (regs : Fin 8 → Bool)
    (p q a b : List Bool) (hm : m ≤ n) :
    let input := state regs p q [] (List.replicate n true ++ false :: a)
      (List.replicate m true ++ false :: b)
    ∃ t e, t+1 ≤ 117*(p.length+q.length)+6*n+144 ∧
      Eval command t input e ∧
      e.stacks 2 = binaryNat (2^(n-m)*(BinaryArithmetic.toNat p-BinaryArithmetic.toNat q)) ∧
      e.stacks 8 = a ∧ e.regs 1 = true := by
  obtain ⟨s,w,hs,he,hv,hl⟩ := subtract_eval regs p q
    (List.replicate n true ++ false :: a) (List.replicate m true ++ false :: b)
  obtain ⟨t,ht,hn⟩ := normalize_eval p q w
    (List.replicate n true ++ false :: a) (List.replicate m true ++ false :: b)
  obtain ⟨mid,hcancel,h8,h9,hword,_⟩ := cancel_eval n m
    (state (fun _ => false) p q (binaryNat (BinaryArithmetic.toNat w))
      (List.replicate n true ++ false :: a) (List.replicate m true ++ false :: b))
    a b hm (by rfl) (by rfl)
  have hword' : mid.stacks 2 = binaryNat (BinaryArithmetic.toNat w) := hword
  obtain ⟨v,e,hvtime,hshift,hout,hcount,hflag⟩ :=
    shift_eval (n-m) (BinaryArithmetic.toNat w) mid a h8 hword'
  have hb := FinalizationBudget.with_header_budget (p.length+q.length) w.length n m (n-m)
    s t (6*m+6) v (by omega) hl hs ht le_rfl hvtime
  refine ⟨s+(t+(6*m+6+v)),e,by omega,he.seq (hn.seq (hcancel.seq hshift)),?_,hout,hflag⟩
  simpa only [hv] using hcount

/-- The outer compiled halt is included in the command's time bound. -/
theorem program_runs (n m : Nat) (regs : Fin 8 → Bool)
    (p q a b : List Bool) (hm : m ≤ n) :
    let input := state regs p q [] (List.replicate n true ++ false :: a)
      (List.replicate m true ++ false :: b)
    ∃ e, RunsIn program (117*(p.length+q.length)+6*n+144)
      (input.withPC (some program.entry)) (e.withPC none) ∧
      e.stacks 2 = binaryNat (2^(n-m)*(BinaryArithmetic.toNat p-BinaryArithmetic.toNat q)) ∧
      e.stacks 8 = a ∧ e.regs 1 = true := by
  obtain ⟨t,e,ht,he,hout,h8,hf⟩ := command_eval n m regs p q a b hm
  exact ⟨e,⟨t+1,ht,compiled_halt_trace he 0 2⟩,hout,h8,hf⟩

/-- Soundness of the signed interpretation is deliberately separate from
the machine's saturating natural subtraction. -/
theorem signed_output (p q : List Bool) (u : Nat)
    (h : BinaryArithmetic.toNat q ≤ BinaryArithmetic.toNat p) :
    ((2^u*(BinaryArithmetic.toNat p-BinaryArithmetic.toNat q) : Nat) : Int) =
      (2^u : Nat) * ((BinaryArithmetic.toNat p : Int)-(BinaryArithmetic.toNat q : Int)) :=
  FinalizationBudget.restored_signed _ _ _ h

#print axioms subtract_eval
#print axioms normalize_eval
#print axioms cancel_eval
#print axioms shift_eval
#print axioms command_eval
#print axioms program_runs
#print axioms signed_output
end GIR.Complexity.SignedFinalizer
