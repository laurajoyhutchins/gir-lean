import GIR.Complexity.Machine.FixedCoefficientAccess
import GIR.Complexity.Machine.GeographicAccumulator
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-! Direct consumption of a fixed-width coefficient suffix. This is not
a sparse polynomial parser: only a physical tape, a reusable width word,
and the existing signed accumulator are used. The caller supplies the
owned suffix at its actual cell boundary; computing/removing the prefix
and constructing the width word are separate producer obligations. -/
namespace GIR.Complexity.DenseOwnedReadout
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open FixedCoefficientTape
open GIR.Algebra.OwnershipQuotient

abbrev Data := StructuredProgram.State 8 8
abbrev Code := Cmd 8 8

def state (regs : Fin 8 → Bool) (pos neg incoming scratch tape width count rev : List Bool) : Data :=
  ⟨regs, ![pos,neg,incoming,scratch,tape,width,count,rev]⟩

def ready (regs : Fin 8 → Bool) (pos neg tape : List Bool) (w : Nat) : Data :=
  state regs pos neg [] [] tape (List.replicate (w+1) true) [] []

def atom (a : StructuredProgram.Atom 8 8) : Code := .base (.atom a)
def cursorRegs : Fin 2 → Fin 8 := Fin.castAdd 6
def cursorPorts : Fin 3 → Fin 8 := ![4,6,7]
def accPorts : Fin 4 → Fin 8 := ![0,1,2,3]

theorem cursorRegs_inj : Function.Injective cursorRegs := Fin.castAdd_injective 2 6
theorem cursorPorts_inj : Function.Injective cursorPorts := by decide
theorem accPorts_inj : Function.Injective accPorts := by decide

/-- Copy the reusable physical width, extract that many bits, restore
their orientation and pop the sign into the existing accumulator port.
No coefficient comparison or normalization of its incoming magnitude. -/
def extract : Code :=
  .seq (.call (StackRoutines.copyProgram 5 6 7 0 1))
    (.seq (.call (ProgramLinking.liftProgram FixedCoefficientCursor.program cursorRegs cursorPorts))
      (.seq (.call (StackRoutines.transferProgram 7 2 0 1))
        (atom (.pop 2 7 1))))

def accumulate : Code :=
  liftCommand GeographicAccumulator.command 0 0 id accPorts

def cell : Code := .seq extract accumulate

def testTape : Code := atom (.peek 4 0 1)
def command : Code := .seq testTape (.while 1 (.seq cell testTape))
def program := compiled command 4 0

/-- Decode only the fixed cell sign/magnitude at the existing accumulator
interface. The tape has no variable-length term header or key. -/
theorem extract_eval (regs : Fin 8 → Bool) (pos neg tail : List Bool)
    (sign : Bool) (mag : List Bool) :
    ∃ rf, Eval extract (15*(mag.length+1)+12)
      (ready regs pos neg ((sign::mag)++tail) mag.length)
      (state rf pos neg mag [] tail (List.replicate (mag.length+1) true) [] []) ∧
      rf 7 = sign := by
  let word := sign::mag
  let width := List.replicate (mag.length+1) true
  let d := ready regs pos neg (word++tail) mag.length
  let a : Data := ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 5 6 d.stacks⟩
  have h1 : Eval (.call (StackRoutines.copyProgram 5 6 7 0 1))
      (7*(mag.length+1)+5) d a := by
    have h := ListRegisterProgram.copy_run (5 : Fin 8) 6 7 (0 : Fin 8) 1
      (by decide) (by decide) (by decide) (by decide) d.regs d.stacks rfl
    exact .call _ (by simpa [d,ready,state] using h)
  have hproj : projectState cursorRegs cursorPorts a =
      FixedCoefficientCursor.data (a.regs ∘ cursorRegs) (word++tail) word.length [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [a,d,ready,state,cursorPorts,FixedCoefficientCursor.data,
      StackRoutines.copyStacks,word]
  let localOut := FixedCoefficientCursor.ready tail 0 (word.reverse++[])
  have ht := StructuredProgram.compiled_halt_trace
    (FixedCoefficientCursor.command_eval (a.regs ∘ cursorRegs) word tail []) 0 2
  rw [← hproj] at ht
  let b := embedState cursorRegs cursorPorts a localOut
  have h2 := eval_call_from_state FixedCoefficientCursor.program cursorRegs cursorPorts a
    cursorRegs_inj cursorPorts_inj ht
  have hb : b = state b.regs pos neg [] [] tail width [] word.reverse := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i
    · exact (embedState_stack_frame cursorRegs cursorPorts a localOut 0 (by decide)).trans rfl
    · exact (embedState_stack_frame cursorRegs cursorPorts a localOut 1 (by decide)).trans rfl
    · exact (embedState_stack_frame cursorRegs cursorPorts a localOut 2 (by decide)).trans rfl
    · exact (embedState_stack_frame cursorRegs cursorPorts a localOut 3 (by decide)).trans rfl
    · exact embedState_stack cursorRegs cursorPorts a localOut cursorPorts_inj 0
    · exact (embedState_stack_frame cursorRegs cursorPorts a localOut 5 (by decide)).trans rfl
    · exact embedState_stack cursorRegs cursorPorts a localOut cursorPorts_inj 1
    · simpa [localOut,FixedCoefficientCursor.ready,FixedCoefficientCursor.data] using
        embedState_stack cursorRegs cursorPorts a localOut cursorPorts_inj 2
  change Eval _ (5*word.length+3) a b at h2
  let c : Data := ⟨readRegs b.regs 0 1 none, StackRoutines.transferStacks 7 2 b.stacks⟩
  have h3 : Eval (.call (StackRoutines.transferProgram 7 2 0 1))
      (3*(b.stacks 7).length+3) b c :=
    .call _ (ListRegisterProgram.transfer_run 7 2 0 1 (by decide) (by decide) b.regs b.stacks)
  have hc : c = state c.regs pos neg word [] tail width [] [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [c,hb,state,StackRoutines.transferStacks]
  let e := (StructuredProgram.Atom.pop 2 7 1 : StructuredProgram.Atom 8 8).eval c
  have h4 : Eval (atom (.pop 2 7 1)) 1 c e := .base (.atom _ _)
  have he : e = state e.regs pos neg mag [] tail width [] [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [e,hc,state,word,StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr]
  have hsign : e.regs 7 = sign := by
    simp [e,hc,state,word,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs]
  have hlen : (b.stacks 7).length = word.length := by rw [hb]; simp [state]
  rw [hlen] at h3
  have h := Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4))
  change Eval extract _ d e at h
  rw [he] at h
  refine ⟨e.regs,?_,hsign⟩
  simpa [word,width,d,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- One fixed-width cell is consumed and its signed contribution added
to the global positive/negative buckets. This invokes the exact same
qualified accumulator as the old stream consumer. -/
theorem cell_eval (regs : Fin 8 → Bool) (pos neg tail : List Bool)
    (w : Nat) (z : Int) (hz : z.natAbs < 2^w) :
    ∃ t e, Eval cell t (ready regs pos neg (encodeCell w z++tail) w) e ∧
      t ≤ 15*(w+1)+12+33*(max (max pos.length neg.length) w+1)+33 ∧
      e.stacks 4 = tail ∧ e.stacks 5 = List.replicate (w+1) true ∧
      (∀ i : Fin 8, i ∈ ([2,3,6,7] : List (Fin 8)) → e.stacks i = []) ∧
      (GeographicAccumulator.totals (projectState id accPorts e)).value =
        (GeographicAccumulator.totals (projectState id accPorts (ready regs pos neg (encodeCell w z++tail) w))).value+z := by
  let mag := GIR.Complexity.encodeCoord w z.natAbs
  let sign := decide (z < 0)
  have hw : mag.length = w := GIR.Complexity.encodeCoord_length _ _
  obtain ⟨rf,he,hsg⟩ := extract_eval regs pos neg tail sign mag
  rw [hw] at he
  let d := state rf pos neg mag [] tail (List.replicate (w+1) true) [] []
  let a := projectState id accPorts d
  obtain ⟨t,b,hb,ht,hv,h2,h3⟩ := GeographicAccumulator.command_eval a (by rfl)
  let e := embedState id accPorts d b
  have ha := eval_liftCommand_from_state GeographicAccumulator.command 0 0 id accPorts
    d Function.injective_id accPorts_inj hb
  have hs : projectState id accPorts e = b := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; exact embedState_register id accPorts d b Function.injective_id i
    · funext i; exact embedState_stack id accPorts d b accPorts_inj i
  have h4 : e.stacks 4 = tail := (embedState_stack_frame id accPorts d b 4 (by decide)).trans rfl
  have h5 : e.stacks 5 = List.replicate (w+1) true :=
    (embedState_stack_frame id accPorts d b 5 (by decide)).trans rfl
  have hl : (a.stacks 2).length = w := hw
  have ht' : t ≤ 33*(max (max pos.length neg.length) w+1)+32 := by
    change t ≤ 33*(max (max pos.length neg.length) mag.length+1)+32 at ht
    rwa [hw] at ht
  have hword : CounterPrograms.value mag = z.natAbs := by
    rw [CounterPrograms.value_eq_toNat]
    have hd : GIR.Complexity.decodeCoord mag = z.natAbs :=
      GIR.Complexity.decode_encodeCoord _ _ hz
    have hcodec (bs : List Bool) : BinaryArithmetic.toNat bs = GIR.Complexity.decodeCoord bs := by
      induction bs with
      | nil => rfl
      | cons bit bs ih => cases bit <;> simp [GIR.Complexity.decodeCoord,ih]
    rw [hcodec,hd]
  have hvalue := congrArg SignedTotals.value hv
  rw [SignedTotals.push_value] at hvalue
  have hsign : a.regs 7 = sign := hsg
  have hmag : CounterPrograms.value (a.stacks 2) = z.natAbs := hword
  rw [hsign,hmag] at hvalue
  have hz' : (if sign then -(z.natAbs : Int) else (z.natAbs : Int)) = z := by
    cases z <;> simp [sign]
  rw [hz'] at hvalue
  have h := Eval.seq he ha
  change Eval cell _ (ready regs pos neg (encodeCell w z++tail) w) e at h
  refine ⟨_,e,h,by omega,h4,h5,?_,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact (embedState_stack id accPorts d b accPorts_inj 2).trans h2
    · exact (embedState_stack id accPorts d b accPorts_inj 3).trans h3
    · exact (embedState_stack_frame id accPorts d b 6 (by decide)).trans rfl
    · exact (embedState_stack_frame id accPorts d b 7 (by decide)).trans rfl
  · rw [hs,hvalue]
    rfl

/-- All actual configurations of the compiled readout are bounded by
the initially allocated tape plus the measured trace length. This
generic physical bound requires no new record-space induction. -/
theorem prefix_space (d : Data) (n : Nat) (e : Data)
    (h : Eval command n d e) :
    ∀ j c, j ≤ n+1 →
      Trace program j (d.withPC (some program.entry)) c →
      dataBits c ≤ stackBits d.stacks+n+1 := by
  intro j c hj hc
  have hs := trace_dataBits program hc
  change dataBits c ≤ stackBits d.stacks+j at hs
  omega

#print axioms extract_eval
#print axioms cell_eval
#print axioms prefix_space
end GIR.Complexity.DenseOwnedReadout
