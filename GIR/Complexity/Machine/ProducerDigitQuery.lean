import GIR.Complexity.Machine.ProducerControllerAdmission
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.CanonicalWordProgram

/-! The controller's unary digit is not a binary color word. Convert an
actual copied digit to the reverse canonical binary query required by the
qualified record equality callback. All costs are for fixed code; the
original controller path is retained by the measured copy at the caller. -/
namespace GIR.Complexity.ProducerDigitQuery
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls CounterPrograms
open CanonicalWordProgram (state zeroRegs transferred)

abbrev Data := State 3 3
abbrev Code := Cmd 3 3

def move (src dst : Fin 3) : Code :=
  .call (StackRoutines.transferProgram src dst 0 1)

theorem move01_eval (regs : Fin 3 → Bool) (w : List Bool) :
    Eval (move 0 1) (3*w.length+3) (state regs w [])
      (state (readRegs regs 0 1 none) [] w.reverse) := by
  have h := CanonicalWordProgram.transfer_eval (state regs w []) 0 1 (by decide)
  have he : transferred (state regs w []) 0 1 =
      state (readRegs regs 0 1 none) [] w.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i <;> simp [transferred,state,StackRoutines.transferStacks]
  rw [he] at h
  exact h

theorem move10_eval (regs : Fin 3 → Bool) (w : List Bool) :
    Eval (move 1 0) (3*w.length+3) (state regs [] w)
      (state (readRegs regs 0 1 none) w.reverse []) := by
  have h := CanonicalWordProgram.transfer_eval (state regs [] w) 1 0 (by decide)
  have he : transferred (state regs [] w) 1 0 =
      state (readRegs regs 0 1 none) w.reverse [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i <;> simp [transferred,state,StackRoutines.transferStacks]
  rw [he] at h
  exact h

def strip : Code := .base (.atom (.pop 1 0 1))

theorem strip_eval (regs : Fin 3 → Bool) (w : List Bool) :
    Eval strip 1 (state regs [] (false::w))
      (state (readRegs regs 0 1 (some false)) [] w) := by
  let d := state regs [] (false::w)
  have he : (StructuredProgram.Atom.pop (1 : Fin 3) (0 : Fin 3) 1).eval d =
      state (readRegs regs 0 1 (some false)) [] w := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i <;> simp [d,state,StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr]
  rw [← he]
  exact .base (.atom _ _)

def count : Code := .call lengthProgram

theorem count_eval (w : List Bool) :
    ∃ t b, t ≤ w.length*(8*w.length+10)+3 ∧ value b = w.length ∧
      b.length ≤ w.length ∧ Eval count t (state zeroRegs w []) (state zeroRegs [] b) := by
  obtain ⟨b,hv,hl,t,ht,hr⟩ := length_correct w
  refine ⟨t,b,ht,hv,hl,.call _ ?_⟩
  have hi : (state zeroRegs w []).withPC (some lengthProgram.entry) =
      BitProgram.initial lengthProgram w := by
    apply congrArg₂ (fun regs stk => BitProgram.Cfg.mk (some lengthProgram.entry) regs stk)
    · rfl
    · funext i; fin_cases i <;> rfl
  have ho : (state zeroRegs [] b).withPC none = BitProgram.terminal lengthProgram b := by
    apply congrArg₂ (fun regs stk => BitProgram.Cfg.mk none regs stk)
    · rfl
    · funext i; fin_cases i <;> rfl
  rw [hi,ho]
  exact hr

theorem readZero : readRegs zeroRegs 0 1 none = zeroRegs := by
  funext i
  fin_cases i <;> rfl

/-- Normalize on stack 1, using stack 0 as temporary, without reversing
the numeric interpretation of the binary counter. -/
def swap : Fin 3 → Fin 3 := ![1,0,2]
theorem swap_inj : Function.Injective swap := by decide

def normalize : Code :=
  .call (ProgramLinking.liftProgram CanonicalWordProgram.normalizeUnsignedProgram id swap)

private theorem swapped (frame : Data) (regs : Fin 3 → Bool) (x y : List Bool) :
    embedState id swap frame (state regs x y) = state regs y x := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    exact embedState_register id swap frame _ Function.injective_id i
  · funext i
    fin_cases i
    · exact embedState_stack id swap frame _ swap_inj 1
    · exact embedState_stack id swap frame _ swap_inj 0
    · exact embedState_stack id swap frame _ swap_inj 2

theorem normalize_eval (regs : Fin 3 → Bool) (w : List Bool) :
    ∃ t, t ≤ 17*w.length+29 ∧ Eval normalize t (state regs [] w)
      (state zeroRegs [] (binaryNat (value w))) := by
  obtain ⟨t,ht,he⟩ := CanonicalWordProgram.normalizeUnsigned_eval regs w
  have h := eval_call_lifted CanonicalWordProgram.normalizeUnsignedProgram id swap
    (state regs [] w) Function.injective_id swap_inj
    (compiled_halt_trace he 0 0)
  rw [swapped,swapped] at h
  exact ⟨t+1,by omega,h⟩

/-- The additional delimiter is removed before counting, including the
zero digit. The binary count is normalized before its final reversal. -/
def command : Code :=
  .seq (move 0 1) (.seq strip (.seq (move 1 0)
    (.seq CanonicalWordProgram.reset (.seq count (.seq normalize (move 1 0))))))

theorem binary_length_of_value (w : List Bool) :
    (binaryNat (value w)).length ≤ w.length+1 := by
  rw [← CanonicalWordProgram.normalized_eq_binaryNat]
  unfold CanonicalWordProgram.normalized CanonicalWordProgram.nonemptyWord
  have hl := CanonicalWordProgram.dropZeroes_length w.reverse
  simp only [List.length_reverse] at hl
  split <;> simp_all only [List.length_cons,List.length_nil,List.length_reverse] <;> omega

/-- A loose quadratic bound is enough: the digit is bounded by the
geographic color count or axis width. The output is precisely the
existing comparison query representation, including canonical zero. -/
theorem command_eval (n : Nat) (regs : Fin 3 → Bool) :
    ∃ t, t ≤ 8*n*n+40*n+60 ∧ Eval command t
      (state regs (ProducerControl.radixWord n) [])
      (state zeroRegs (binaryNat n).reverse []) := by
  let a := readRegs regs 0 1 none
  let b := readRegs a 0 1 (some false)
  let c := readRegs b 0 1 none
  have h1 := move01_eval regs (ProducerControl.radixWord n)
  have hrev : (ProducerControl.radixWord n).reverse = false :: List.replicate n true := by
    simp [ProducerControl.radixWord]
  have hlen : (ProducerControl.radixWord n).length = n+1 := by
    simp [ProducerControl.radixWord]
  rw [hrev,hlen] at h1
  have h2 := strip_eval a (List.replicate n true)
  have h3 := move10_eval b (List.replicate n true)
  simp only [List.length_replicate,List.reverse_replicate] at h3
  have h4 := CanonicalWordProgram.reset_eval c (List.replicate n true)
  obtain ⟨u,w,hu,hv,hw,h5⟩ := count_eval (List.replicate n true)
  simp only [List.length_replicate] at hu hv hw
  obtain ⟨v,hv',h6⟩ := normalize_eval zeroRegs w
  have hbin := binary_length_of_value w
  rw [hv] at hbin h6
  have h7 := move10_eval zeroRegs (binaryNat n)
  rw [readZero] at h7
  refine ⟨_,?_,h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))) )⟩
  have hmul : n*(8*n+10) = 8*n*n+10*n := by ring
  rw [hmul] at hu
  omega

#print axioms count_eval
#print axioms normalize_eval
#print axioms command_eval
end GIR.Complexity.ProducerDigitQuery
