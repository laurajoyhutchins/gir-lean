import GIR.Complexity.Machine.ScalarTermFrame

/-! Canonical sparse scalar production: test the actual magnitude word,
construct the scalar payload, and emit it exactly when nonzero. -/
namespace GIR.Complexity.SparseScalarRecord
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open SubexpNormalizeProgram (filterState emitIfSelected emitIfSelected_eval emitIfSelected_steps_le emitIfSelectedSteps)
abbrev Data := StructuredProgram.State 5 6
abbrev Code := Cmd 5 6

def state (r : Fin 5 → Bool) (width key mag rev scratch acc : List Bool) : Data :=
  ⟨r, fun i => match i.val with
    | 0 => width | 1 => key | 2 => mag | 3 => rev | 4 => scratch | _ => acc⟩
def atom (a : StructuredProgram.Atom 5 6) : Code := .base (.atom a)
def nonzero : Code := .seq (atom (.pop 2 0 1))
  (.seq (atom (.peek 2 1 2)) (.seq (atom (.bor 4 0 2)) (atom (.push 2 0))))
def frameRegs : Fin 4 → Fin 5 := Fin.castAdd 1
def frameStacks : Fin 5 → Fin 6 := Fin.castAdd 1
def emitRegs : Fin 3 → Fin 5 := ![0,1,4]
def emitStacks : Fin 4 → Fin 6 := ![1,4,5,3]
theorem frameRegs_inj : Function.Injective frameRegs := Fin.castAdd_injective 4 1
theorem frameStacks_inj : Function.Injective frameStacks := Fin.castAdd_injective 5 1
theorem emitRegs_inj : Function.Injective emitRegs := by decide
theorem emitStacks_inj : Function.Injective emitStacks := by decide

def frame : Code := liftCommand ScalarTermFrame.command 0 1 frameRegs frameStacks
def reversePayload : Code := .call (StackRoutines.transferProgram 1 3 0 1)
def emit : Code := liftCommand emitIfSelected 0 2 emitRegs emitStacks
def command : Code := .seq nonzero (.seq frame (.seq reversePayload emit))
def append (W : Nat) (z : Int) (acc : List (List Bool)) : List (List Bool) :=
  if z = 0 then acc else ScalarTermFrame.payload W z :: acc

/-- Read the first canonical digit and test for a nonempty tail. Restore
the popped digit before any arithmetic or serialization proceeds. -/
theorem nonzero_eval (W m : Nat) (r : Fin 5 → Bool) (scratch acc : List Bool) :
    ∃ q, Eval nonzero 4
      (state r (List.replicate W true) [] (binaryNat m) [] scratch acc)
      (state q (List.replicate W true) [] (binaryNat m) [] scratch acc) ∧
      q 3 = r 3 ∧ q 4 = decide (m ≠ 0) := by
  let d := state r (List.replicate W true) [] (binaryNat m) [] scratch acc
  let a := (StructuredProgram.Atom.pop 2 0 1).eval d
  let b := (StructuredProgram.Atom.peek 2 1 2).eval a
  let c := (StructuredProgram.Atom.bor 4 0 2).eval b
  let e := (StructuredProgram.Atom.push 2 0).eval c
  have he : Eval nonzero 4 d e :=
    (Eval.base (StructuredProgram.Eval.atom _ d)).seq
      ((Eval.base (StructuredProgram.Eval.atom _ a)).seq
        ((Eval.base (StructuredProgram.Eval.atom _ b)).seq
          (Eval.base (StructuredProgram.Eval.atom _ c))))
  have hn := binaryNat_ne_nil m
  cases hword : binaryNat m with
  | nil => exact (hn hword).elim
  | cons bit tail =>
    have hd : d.stacks 2 = bit::tail := hword
    have ht : (bit || !tail.isEmpty) = decide (m ≠ 0) := by
      have hv := BatchRecordModel.binaryNat_toNat m
      rw [hword] at hv
      cases tail with
      | nil =>
        cases bit <;> simp [BinaryArithmetic.toNat,BinaryArithmetic.bitVal] at hv ⊢ <;> omega
      | cons j js =>
        have hm : m ≠ 0 := by intro h; rw [h,binaryNat_zero] at hword; cases hword
        simp [hm]
    have hp : tail.head?.isSome = !tail.isEmpty := by cases tail <;> rfl
    have hstate : e = state e.regs (List.replicate W true) [] (binaryNat m) [] scratch acc := by
      apply congrArg₂ StructuredProgram.State.mk
      · rfl
      · funext i
        fin_cases i <;> simp [e,c,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg,execInstr,readRegs,hd,d,state,hword]
    refine ⟨e.regs,?_,?_,?_⟩
    · rw [← hword] -- the input and output are still the original canonical word
      exact hstate ▸ he
    · rfl
    · simp [e,c,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,readRegs,hd,hp,← ht]

theorem frame_eval (W : Nat) (z : Int) (r : Fin 5 → Bool) (scratch acc : List Bool)
    (hs : r 3 = decide (z < 0)) :
    ∃ q, Eval frame (10*W+8*(binaryNat z.natAbs).length+19)
      (state r (List.replicate W true) [] (binaryNat z.natAbs) [] scratch acc)
      (state q [] (ScalarTermFrame.payload W z) [] [] scratch acc) ∧ q 4 = r 4 := by
  let d := state r (List.replicate W true) [] (binaryNat z.natAbs) [] scratch acc
  let v := projectState frameRegs frameStacks d
  have hv : v = ScalarTermFrame.state (r ∘ frameRegs) (List.replicate W true) [] (binaryNat z.natAbs) [] scratch := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  obtain ⟨q,hq⟩ := ScalarTermFrame.command_eval W z (r ∘ frameRegs) scratch hs
  rw [← hv] at hq
  let b := ScalarTermFrame.state q [] (ScalarTermFrame.payload W z) [] [] scratch
  let e := embedState frameRegs frameStacks d b
  have he := eval_liftCommand_from_state ScalarTermFrame.command 0 1 frameRegs frameStacks d
    frameRegs_inj frameStacks_inj hq
  have hstate : e = state e.regs [] (ScalarTermFrame.payload W z) [] [] scratch acc := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i
      · exact embedState_stack frameRegs frameStacks d b frameStacks_inj 0
      · exact embedState_stack frameRegs frameStacks d b frameStacks_inj 1
      · exact embedState_stack frameRegs frameStacks d b frameStacks_inj 2
      · exact embedState_stack frameRegs frameStacks d b frameStacks_inj 3
      · exact embedState_stack frameRegs frameStacks d b frameStacks_inj 4
      · exact embedState_stack_frame frameRegs frameStacks d b 5 (by decide)
  refine ⟨e.regs,?_,embedState_register_frame frameRegs frameStacks d b 4 (by decide)⟩
  rw [show 10*W+8*(binaryNat z.natAbs).length+19 = (10*W+8*(binaryNat z.natAbs).length+18)+1 by omega]
  exact hstate ▸ he

theorem reverse_eval (r : Fin 5 → Bool) (bits scratch acc : List Bool) :
    ∃ q, Eval reversePayload (3*bits.length+3) (state r [] bits [] [] scratch acc)
      (state q [] [] [] bits.reverse scratch acc) ∧ q 4 = r 4 := by
  let d := state r [] bits [] [] scratch acc
  let b : Data := ⟨readRegs d.regs 0 1 none,StackRoutines.transferStacks 1 3 d.stacks⟩
  have he : Eval reversePayload (3*bits.length+3) d b :=
    .call _ (ListRegisterProgram.transfer_run 1 3 0 1 (by decide) (by decide) d.regs d.stacks)
  have hstate : b = state b.regs [] [] [] bits.reverse scratch acc := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i <;> first | rfl | simp [d,state,StackRoutines.transferStacks]
  exact ⟨b.regs,hstate ▸ he,StackRoutines.readRegs_frame d.regs 0 1 4 none (by decide) (by decide)⟩

theorem emit_eval (r : Fin 5 → Bool) (bits scratch acc : List Bool) :
    ∃ q n, Eval emit n (state r [] [] [] bits.reverse scratch acc)
      (state q [] [] [] [] scratch (if r 4 then true::(Encoding.frame bits++acc) else acc)) ∧
      n ≤ 5*bits.length+12 := by
  let d := state r [] [] [] bits.reverse scratch acc
  let src := filterState (r 0) (r 1) (r 4) [] scratch acc bits.reverse
  let dst := filterState false true false [] scratch (if r 4 then true::(Encoding.frame bits++acc) else acc) []
  have hp : projectState emitRegs emitStacks d = src := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  have he := emitIfSelected_eval (r 4) bits [] scratch acc (r 0) (r 1)
  change Eval emitIfSelected _ src dst at he
  rw [← hp] at he
  let e := embedState emitRegs emitStacks d dst
  have h := eval_liftCommand_from_state emitIfSelected 0 2 emitRegs emitStacks d emitRegs_inj emitStacks_inj he
  have hstate : e = state e.regs [] [] [] [] scratch (if r 4 then true::(Encoding.frame bits++acc) else acc) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i
      · exact embedState_stack_frame emitRegs emitStacks d dst 0 (by decide)
      · exact embedState_stack emitRegs emitStacks d dst emitStacks_inj 0
      · exact embedState_stack_frame emitRegs emitStacks d dst 2 (by decide)
      · exact embedState_stack emitRegs emitStacks d dst emitStacks_inj 3
      · exact embedState_stack emitRegs emitStacks d dst emitStacks_inj 1
      · exact embedState_stack emitRegs emitStacks d dst emitStacks_inj 2
  exact ⟨e.regs,emitIfSelectedSteps (r 4) bits+1,hstate ▸ h,emitIfSelected_steps_le _ _⟩

/-- Actual sparse record production, including the zero suppression guard.
The incoming list need not be empty. Prepending is exact and all consumed
ports are empty at the endpoint. -/
theorem command_eval (W : Nat) (z : Int) (r : Fin 5 → Bool) (scratch : List Bool)
    (acc : List (List Bool)) (hs : r 3 = decide (z < 0)) :
    ∃ q n, Eval command n
      (state r (List.replicate W true) [] (binaryNat z.natAbs) [] scratch (encodeRecords acc))
      (state q [] [] [] [] scratch (encodeRecords (append W z acc))) ∧
      n ≤ 10*W+8*(binaryNat z.natAbs).length+8*(ScalarTermFrame.payload W z).length+38 := by
  obtain ⟨r1,h1,hs1,hflag⟩ := nonzero_eval W z.natAbs r scratch (encodeRecords acc)
  obtain ⟨r2,h2,hflag2⟩ := frame_eval W z r1 scratch (encodeRecords acc) (hs1.trans hs)
  obtain ⟨r3,h3,hflag3⟩ := reverse_eval r2 (ScalarTermFrame.payload W z) scratch (encodeRecords acc)
  obtain ⟨r4,n,h4,hn⟩ := emit_eval r3 (ScalarTermFrame.payload W z) scratch (encodeRecords acc)
  have hf : r3 4 = decide (z ≠ 0) := by
    rw [hflag3,hflag2,hflag]
    simp
  have ho : (if r3 4 then true::(Encoding.frame (ScalarTermFrame.payload W z)++encodeRecords acc) else encodeRecords acc) =
      encodeRecords (append W z acc) := by
    rw [hf]
    by_cases hz : z = 0 <;> simp [append,hz] <;> rfl
  rw [ho] at h4
  refine ⟨r4,4+((10*W+8*(binaryNat z.natAbs).length+19)+((3*(ScalarTermFrame.payload W z).length+3)+n)),
    h1.seq (h2.seq (h3.seq h4)),by omega⟩

#print axioms nonzero_eval
#print axioms frame_eval
#print axioms reverse_eval
#print axioms emit_eval
#print axioms command_eval
end GIR.Complexity.SparseScalarRecord
