import GIR.Complexity.Machine.AdviceTableFinalizationBridge
import GIR.Complexity.Machine.SparseScalarRecord

/-! Route the canonical advice constant directly into sparse scalar
production on the same machine state. The unary width and record
accumulator are separate physical ports, preserved by the advice scan. -/
namespace GIR.Complexity.AdviceScalarRecordBridge
open GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open AdviceConstant (mass)
open AdviceTableTraversal (finalizerCost FinalizerContract)

abbrev Data := StructuredProgram.State 25 18
abbrev Code := Cmd 25 18

def adviceRegs : Fin 21 → Fin 25 := Fin.castAdd 4
def adviceStacks : Fin 13 → Fin 18 := Fin.castAdd 5
def scalarRegs : Fin 5 → Fin 25 := ![21,22,23,10,24]
def scalarStacks : Fin 6 → Fin 18 := ![13,14,2,15,16,17]
theorem adviceRegs_inj : Function.Injective adviceRegs := Fin.castAdd_injective 21 4
theorem adviceStacks_inj : Function.Injective adviceStacks := Fin.castAdd_injective 13 5
theorem scalarRegs_inj : Function.Injective scalarRegs := by decide
theorem scalarStacks_inj : Function.Injective scalarStacks := by decide

def adviceView (a : Data) := projectState adviceRegs adviceStacks a
def evaluate (finish : Cmd 14 8) : Code :=
  liftCommand (.seq AdviceTableTraversal.command (AdviceTableTraversal.finalize finish))
    7 2 adviceRegs adviceStacks
def emitScalar : Code := liftCommand SparseScalarRecord.command 0 5 scalarRegs scalarStacks
def command (finish : Cmd 14 8) : Code := .seq (evaluate finish) emitScalar

def allowance (W : Nat) (z : Int) : Nat :=
  10*W+8*(binaryNat z.natAbs).length+8*(ScalarTermFrame.payload W z).length+39

theorem advice_frame (a : Data) (b : AdviceTableTraversal.Data) (i : Fin 18) (hi : 13 ≤ i.val) :
    (embedState adviceRegs adviceStacks a b).stacks i = a.stacks i := by
  apply embedState_stack_frame
  rintro ⟨j,hj⟩
  have h := congrArg (fun x : Fin 18 => x.val) hj
  change j.val = i.val at h
  omega

theorem scalar_frame (a : Data) (b : SparseScalarRecord.Data) (i : Fin 18)
    (hi : i ≠ 2) (hj : i.val < 13) :
    (embedState scalarRegs scalarStacks a b).stacks i = a.stacks i := by
  apply embedState_stack_frame
  rintro ⟨j,h⟩
  fin_cases j
  · have he : i.val = 13 := (congrArg Fin.val h).symm
    omega
  · have he : i.val = 14 := (congrArg Fin.val h).symm
    omega
  · exact hi h.symm
  · have he : i.val = 15 := (congrArg Fin.val h).symm
    omega
  · have he : i.val = 16 := (congrArg Fin.val h).symm
    omega
  · have he : i.val = 17 := (congrArg Fin.val h).symm
    omega

/-- Physically route the scalar command onto the canonical magnitude and
sign ports. No semantic value is written by this adapter. -/
theorem emitScalar_eval (a : Data) (W : Nat) (z : Int) (acc : List (List Bool))
    (h13 : a.stacks 13 = List.replicate W true) (h14 : a.stacks 14 = [])
    (h2 : a.stacks 2 = binaryNat z.natAbs) (h15 : a.stacks 15 = [])
    (h16 : a.stacks 16 = []) (h17 : a.stacks 17 = encodeRecords acc)
    (hs : a.regs 10 = decide (z < 0)) :
    ∃ n b, Eval emitScalar n a b ∧ n ≤ allowance W z ∧
      b.stacks 17 = encodeRecords (SparseScalarRecord.append W z acc) ∧
      b.stacks 2 = [] ∧ b.stacks 13 = [] ∧ b.stacks 14 = [] ∧ b.stacks 15 = [] ∧ b.stacks 16 = [] ∧
      (∀ i : Fin 18, i ≠ 2 → i.val < 13 → b.stacks i = a.stacks i) := by
  let r := a.regs ∘ scalarRegs
  have hview : projectState scalarRegs scalarStacks a =
      SparseScalarRecord.state r (List.replicate W true) [] (binaryNat z.natAbs) [] [] (encodeRecords acc) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i
      · exact h13
      · exact h14
      · exact h2
      · exact h15
      · exact h16
      · exact h17
  obtain ⟨q,n,he,hn⟩ := SparseScalarRecord.command_eval W z r [] acc hs
  rw [← hview] at he
  let c := SparseScalarRecord.state q [] [] [] [] [] (encodeRecords (SparseScalarRecord.append W z acc))
  let b := embedState scalarRegs scalarStacks a c
  have hb := eval_liftCommand_from_state SparseScalarRecord.command 0 5 scalarRegs scalarStacks a
    scalarRegs_inj scalarStacks_inj he
  refine ⟨n+1,b,hb,?_,?_,?_,?_,?_,?_,?_,scalar_frame a c⟩
  · unfold allowance
    omega
  · exact embedState_stack scalarRegs scalarStacks a c scalarStacks_inj 5
  · exact embedState_stack scalarRegs scalarStacks a c scalarStacks_inj 2
  · exact embedState_stack scalarRegs scalarStacks a c scalarStacks_inj 0
  · exact embedState_stack scalarRegs scalarStacks a c scalarStacks_inj 1
  · exact embedState_stack scalarRegs scalarStacks a c scalarStacks_inj 3
  · exact embedState_stack scalarRegs scalarStacks a c scalarStacks_inj 4

/-- Complete physical handoff from the serialized advice table to its
sparse constant term record. Only the concrete arithmetic contract is
needed; width and output accumulation are real preloaded stack words. -/
theorem command_eval (finish : Cmd 14 8) (hf : FinalizerContract finish)
    (s : Mask) (d B W : Nat) (vs : List Int) (r : Fin 21 → Bool) (suffix : List Bool)
    (hl : (hintKeys s.length d).length = vs.length)
    (hmass : mass ((hintKeys s.length d).zip vs) ≤ 2^B) (v p f : Bool)
    (a : Data) (acc : List (List Bool))
    (hstart : adviceView a = RecordPrograms.state AdviceTableTraversal.outer
      (AdviceTableTraversal.clean r ⟨0,0⟩ s [] []) v p f
      (encodeRecords (AdviceTableTraversal.records (hintKeys s.length d) vs) ++ suffix) [])
    (h13 : a.stacks 13 = List.replicate W true) (h14 : a.stacks 14 = [])
    (h15 : a.stacks 15 = []) (h16 : a.stacks 16 = []) (h17 : a.stacks 17 = encodeRecords acc) :
    let entries := (hintKeys s.length d).zip vs
    let z := GIR.Linear.constant s d (lookup (hintKeys s.length d) vs)
    ∃ n b, Eval (command finish) n a b ∧
      n ≤ 3+entries.length*(42*s.length+60*B+289)+finalizerCost B+1+allowance W z ∧
      b.stacks 17 = encodeRecords (SparseScalarRecord.append W z acc) ∧
      b.stacks 2 = [] ∧ b.stacks 13 = [] ∧ b.stacks 14 = [] ∧ b.stacks 15 = [] ∧ b.stacks 16 = [] ∧
      b.stacks 6 = s ∧ b.stacks 7 = suffix := by
  let entries := (hintKeys s.length d).zip vs
  let z := GIR.Linear.constant s d (lookup (hintKeys s.length d) vs)
  obtain ⟨n,b,hb,hn,hmag,hsign,hquery,htail⟩ :=
    AdviceTableTraversal.traverse_finalize_eval finish hf s d B vs r suffix hl hmass v p f
  rw [← hstart] at hb
  let c := embedState adviceRegs adviceStacks a b
  have he := eval_liftCommand_from_state (.seq AdviceTableTraversal.command (AdviceTableTraversal.finalize finish))
    7 2 adviceRegs adviceStacks a adviceRegs_inj adviceStacks_inj hb
  have hm : c.stacks 2 = binaryNat z.natAbs :=
    (embedState_stack adviceRegs adviceStacks a b adviceStacks_inj 2).trans hmag
  have hs : c.regs 10 = decide (z < 0) :=
    (embedState_register adviceRegs adviceStacks a b adviceRegs_inj 10).trans hsign
  obtain ⟨m,e,hout,hm',hacc,h2,h13',h14',h15',h16',hframe⟩ := emitScalar_eval c W z acc
    ((advice_frame a b 13 (by decide)).trans h13)
    ((advice_frame a b 14 (by decide)).trans h14) hm
    ((advice_frame a b 15 (by decide)).trans h15)
    ((advice_frame a b 16 (by decide)).trans h16)
    ((advice_frame a b 17 (by decide)).trans h17) hs
  refine ⟨(n+1)+m,e,he.seq hout,?_,hacc,h2,h13',h14',h15',h16',?_,?_⟩
  · change (n+1)+m ≤ 3+entries.length*(42*s.length+60*B+289)+finalizerCost B+1+allowance W z
    change n ≤ 3+entries.length*(42*s.length+60*B+289)+finalizerCost B at hn
    omega
  · exact (hframe 6 (by decide) (by decide)).trans
      ((embedState_stack adviceRegs adviceStacks a b adviceStacks_inj 6).trans hquery)
  · exact (hframe 7 (by decide) (by decide)).trans
      ((embedState_stack adviceRegs adviceStacks a b adviceStacks_inj 7).trans htail)

#print axioms emitScalar_eval
#print axioms command_eval
end GIR.Complexity.AdviceScalarRecordBridge
