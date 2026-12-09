import GIR.Complexity.Machine.ZeroExponentFrame
import GIR.Complexity.Machine.ProducerFrameMachine
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Form the exact constant term record from a physical unary width,
canonical magnitude and sign. The magnitude is already canonical, so no
second normalization pass is required. -/
namespace GIR.Complexity.ScalarTermFrame
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open SubexpNormalizeProgram (filterState)
abbrev Data := StructuredProgram.State 4 5
abbrev Code := Cmd 4 5

def state (r : Fin 4 → Bool) (width key mag rev scratch : List Bool) : Data :=
  ⟨r, fun i => match i.val with
    | 0 => width | 1 => key | 2 => mag | 3 => rev | _ => scratch⟩
def coordinatePorts : Fin 3 → Fin 5 := ![0,1,2]
def headerRegs : Fin 3 → Fin 4 := ![0,1,3]
def headerStacks : Fin 4 → Fin 5 := ![0,4,1,3]
theorem coordinatePorts_inj : Function.Injective coordinatePorts := by decide
theorem headerRegs_inj : Function.Injective headerRegs := by decide
theorem headerStacks_inj : Function.Injective headerStacks := by decide

def coordinates : Code := liftCommand ZeroExponentFrame.command 0 1 id coordinatePorts
def reverseMagnitude : Code := .call (StackRoutines.transferProgram 2 3 0 1)
def header : Code := liftCommand ProducerFrameMachine.termHeader 3 2 headerRegs headerStacks
def command : Code := .seq coordinates (.seq reverseMagnitude header)

def key (W : Nat) : List Bool := encodeRecords ((List.replicate W 0).map binaryNat)
def payload (W : Nat) (z : Int) : List Bool := (termWords binaryNat (List.replicate W 0,z)).payload

theorem coordinates_eval (W : Nat) (r : Fin 4 → Bool) (mag scratch : List Bool) :
    ∃ q, Eval coordinates (10*W+5) (state r (List.replicate W true) [] mag [] scratch)
      (state q [] (key W) mag [] scratch) ∧ q 3 = r 3 := by
  let d := state r (List.replicate W true) [] mag [] scratch
  let v := projectState id coordinatePorts d
  obtain ⟨b,hb,h0,h1,h2,hs⟩ := ZeroExponentFrame.command_eval W v rfl rfl
  let c := embedState id coordinatePorts d b
  have he := eval_liftCommand_from_state ZeroExponentFrame.command 0 1 id coordinatePorts d
    Function.injective_id coordinatePorts_inj hb
  have hstate : c = state c.regs [] (key W) mag [] scratch := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i
      · exact (embedState_stack id coordinatePorts d b coordinatePorts_inj 0).trans h0
      · exact (embedState_stack id coordinatePorts d b coordinatePorts_inj 1).trans h1
      · exact (embedState_stack id coordinatePorts d b coordinatePorts_inj 2).trans h2
      · exact embedState_stack_frame id coordinatePorts d b 3 (by decide)
      · exact embedState_stack_frame id coordinatePorts d b 4 (by decide)
  refine ⟨c.regs,?_,(embedState_register id coordinatePorts d b Function.injective_id 3).trans hs⟩
  rw [show 10*W+5 = (10*W+4)+1 by omega]
  exact hstate ▸ he

theorem reverse_eval (r : Fin 4 → Bool) (k m scratch : List Bool) :
    ∃ q, Eval reverseMagnitude (3*m.length+3) (state r [] k m [] scratch)
      (state q [] k [] m.reverse scratch) ∧ q 3 = r 3 := by
  let d := state r [] k m [] scratch
  let b : Data := ⟨readRegs d.regs 0 1 none,StackRoutines.transferStacks 2 3 d.stacks⟩
  have he : Eval reverseMagnitude (3*m.length+3) d b :=
    .call _ (ListRegisterProgram.transfer_run 2 3 0 1 (by decide) (by decide) d.regs d.stacks)
  have hstate : b = state b.regs [] k [] m.reverse scratch := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i <;> first | rfl | simp [b,d,state,StackRoutines.transferStacks]
  exact ⟨b.regs,hstate ▸ he,StackRoutines.readRegs_frame d.regs 0 1 3 none (by decide) (by decide)⟩

theorem header_eval (W : Nat) (z : Int) (r : Fin 4 → Bool) (scratch : List Bool)
    (hs : r 3 = decide (z < 0)) :
    ∃ q, Eval header (5*(binaryNat z.natAbs).length+10)
      (state r [] (key W) [] (binaryNat z.natAbs).reverse scratch)
      (state q [] (payload W z) [] [] scratch) := by
  let w := termWords binaryNat (List.replicate W 0,z)
  let d := state r [] (key W) [] (binaryNat z.natAbs).reverse scratch
  let src := filterState (r 0) (r 1) w.negative [] scratch (encodeRecords w.coordinates) w.magnitude.reverse
  let dst := filterState true true w.negative [] scratch w.payload []
  have hsrc : projectState headerRegs headerStacks d = src := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i
      · rfl
      · rfl
      · exact hs
    · funext i; fin_cases i <;> rfl
  have he : Eval ProducerFrameMachine.termHeader (5*w.magnitude.length+9) src dst :=
    ProducerFrameMachine.termHeader_eval w [] scratch (r 0) (r 1)
  rw [← hsrc] at he
  let b := embedState headerRegs headerStacks d dst
  have hb := eval_liftCommand_from_state ProducerFrameMachine.termHeader 3 2 headerRegs headerStacks d
    headerRegs_inj headerStacks_inj he
  have hstate : b = state b.regs [] (payload W z) [] [] scratch := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i
      · exact embedState_stack headerRegs headerStacks d dst headerStacks_inj 0
      · exact embedState_stack headerRegs headerStacks d dst headerStacks_inj 2
      · exact embedState_stack_frame headerRegs headerStacks d dst 2 (by decide)
      · exact embedState_stack headerRegs headerStacks d dst headerStacks_inj 3
      · exact embedState_stack headerRegs headerStacks d dst headerStacks_inj 1
  refine ⟨b.regs,?_⟩
  rw [show 5*(binaryNat z.natAbs).length+10 = (5*w.magnitude.length+9)+1 by rfl]
  exact hstate ▸ hb

/-- A single measured constant term frame, including its actual zero
coordinate generation. The zero coefficient is still framed; the sparse
emitter must suppress it, which is a separate measured operation. -/
theorem command_eval (W : Nat) (z : Int) (r : Fin 4 → Bool) (scratch : List Bool)
    (hs : r 3 = decide (z < 0)) :
    ∃ q, Eval command (10*W+8*(binaryNat z.natAbs).length+18)
      (state r (List.replicate W true) [] (binaryNat z.natAbs) [] scratch)
      (state q [] (payload W z) [] [] scratch) := by
  obtain ⟨r1,h1,hs1⟩ := coordinates_eval W r (binaryNat z.natAbs) scratch
  obtain ⟨r2,h2,hs2⟩ := reverse_eval r1 (key W) (binaryNat z.natAbs) scratch
  obtain ⟨r3,h3⟩ := header_eval W z r2 scratch (hs2.trans (hs1.trans hs))
  refine ⟨r3,?_⟩
  rw [show 10*W+8*(binaryNat z.natAbs).length+18 =
    (10*W+5)+((3*(binaryNat z.natAbs).length+3)+(5*(binaryNat z.natAbs).length+10)) by omega]
  exact h1.seq (h2.seq h3)

#print axioms coordinates_eval
#print axioms reverse_eval
#print axioms header_eval
#print axioms command_eval
end GIR.Complexity.ScalarTermFrame
