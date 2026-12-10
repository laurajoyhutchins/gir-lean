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

open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

/-- Generalize the old canonical accumulator boundary to padded incoming
magnitudes. The existing call already handles these without a parser. -/
private theorem paddedAccumulator_eval (d : GeographicAccumulator.Data)
    (a : SignedTotals) (m : Nat)
    (hp : d.stacks 0 = binaryNat a.positive)
    (hn : d.stacks 1 = binaryNat a.negative)
    (hm : CounterPrograms.value (d.stacks 2) = m)
    (hc : d.stacks 3 = []) :
    ∃ t e, Eval GeographicAccumulator.command t d e ∧
      t ≤ 33*(max (max (d.stacks 0).length (d.stacks 1).length)
        (d.stacks 2).length+1)+32 ∧
      e.stacks 0 = binaryNat (a.push (d.regs 7) m).positive ∧
      e.stacks 1 = binaryNat (a.push (d.regs 7) m).negative ∧
      e.stacks 2 = [] ∧ e.stacks 3 = [] := by
  cases h : d.regs 7 with
  | false =>
    obtain ⟨t,e,he,ht,h0,h1,h2,h3⟩ :=
      GeographicAccumulator.callBucket_eval false d hc
    change t ≤ 33*(max (d.stacks 0).length (d.stacks 2).length+1)+31 at ht
    change e.stacks 0 = binaryNat (CounterPrograms.value (d.stacks 0)+CounterPrograms.value (d.stacks 2)) at h0
    change e.stacks 1 = d.stacks 1 at h1
    have hb : max (d.stacks 0).length (d.stacks 2).length ≤
        max (max (d.stacks 0).length (d.stacks 1).length) (d.stacks 2).length := by omega
    refine ⟨t+1,e,.ite_false h he,by omega,?_,?_,h2,h3⟩
    · simpa [SignedTotals.push,h,hp,hm,GeographicAccumulator.binaryNat_value] using h0
    · simpa [SignedTotals.push,h,hn] using h1
  | true =>
    obtain ⟨t,e,he,ht,h1,h0,h2,h3⟩ :=
      GeographicAccumulator.callBucket_eval true d hc
    change t ≤ 33*(max (d.stacks 1).length (d.stacks 2).length+1)+31 at ht
    change e.stacks 1 = binaryNat (CounterPrograms.value (d.stacks 1)+CounterPrograms.value (d.stacks 2)) at h1
    change e.stacks 0 = d.stacks 0 at h0
    have hb : max (d.stacks 1).length (d.stacks 2).length ≤
        max (max (d.stacks 0).length (d.stacks 1).length) (d.stacks 2).length := by omega
    refine ⟨t+1,e,.ite_true h he,by omega,?_,?_,h2,h3⟩
    · simpa [SignedTotals.push,h,hp] using h0
    · simpa [SignedTotals.push,h,hn,hm,GeographicAccumulator.binaryNat_value] using h1

def bucketState (regs : Fin 8 → Bool) (a : SignedTotals) (tape : List Bool) (w : Nat) : Data :=
  ready regs (binaryNat a.positive) (binaryNat a.negative) tape w

def cellBudget (w B : Nat) : Nat :=
  15*(w+1)+12+33*(max (B+1) w+1)+33

private theorem codec_value (bs : List Bool) :
    CounterPrograms.value bs = GIR.Complexity.decodeCoord bs := by
  rw [CounterPrograms.value_eq_toNat]
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [GIR.Complexity.decodeCoord,ih]

/-- Direct bucket accumulation, including the canonical output words.
The only mass premise is the existing two-bucket absolute budget. -/
theorem cell_canonical (regs : Fin 8 → Bool) (a : SignedTotals)
    (tail : List Bool) (w B : Nat) (z : Int)
    (hz : z.natAbs < 2^w) (hB : a.positive+a.negative ≤ 2^B) :
    ∃ t rf, Eval cell t (bucketState regs a (encodeCell w z++tail) w)
      (bucketState rf (a.addInt z) tail w) ∧ t ≤ cellBudget w B := by
  let mag := GIR.Complexity.encodeCoord w z.natAbs
  let sign := decide (z < 0)
  have hw : mag.length = w := GIR.Complexity.encodeCoord_length _ _
  obtain ⟨rf,he,hsg⟩ := extract_eval regs (binaryNat a.positive) (binaryNat a.negative)
    tail sign mag
  rw [hw] at he
  let d := state rf (binaryNat a.positive) (binaryNat a.negative)
    mag [] tail (List.replicate (w+1) true) [] []
  let localIn := projectState id accPorts d
  have hm : CounterPrograms.value (localIn.stacks 2) = z.natAbs := by
    change CounterPrograms.value mag = z.natAbs
    rw [codec_value]
    exact GIR.Complexity.decode_encodeCoord _ _ hz
  obtain ⟨t,b,hb,ht,h0,h1,h2,h3⟩ :=
    paddedAccumulator_eval localIn a z.natAbs rfl rfl hm rfl
  have hsign : localIn.regs 7 = sign := hsg
  rw [hsign] at h0 h1
  let e := embedState id accPorts d b
  have hacc := eval_liftCommand_from_state GeographicAccumulator.command 0 0 id accPorts
    d Function.injective_id accPorts_inj hb
  have hshape : e = bucketState e.regs (a.addInt z) tail w := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i
    · exact (embedState_stack id accPorts d b accPorts_inj 0).trans h0
    · exact (embedState_stack id accPorts d b accPorts_inj 1).trans h1
    · exact (embedState_stack id accPorts d b accPorts_inj 2).trans h2
    · exact (embedState_stack id accPorts d b accPorts_inj 3).trans h3
    · exact (embedState_stack_frame id accPorts d b 4 (by decide)).trans rfl
    · exact (embedState_stack_frame id accPorts d b 5 (by decide)).trans rfl
    · exact (embedState_stack_frame id accPorts d b 6 (by decide)).trans rfl
    · exact (embedState_stack_frame id accPorts d b 7 (by decide)).trans rfl
  rw [hshape] at hacc
  have hpl : (binaryNat a.positive).length ≤ B+1 :=
    binaryNat_length_le (by omega)
  have hnl : (binaryNat a.negative).length ≤ B+1 :=
    binaryNat_length_le (by omega)
  change t ≤ 33*(max (max (binaryNat a.positive).length (binaryNat a.negative).length)
      mag.length+1)+32 at ht
  rw [hw] at ht
  have hmax : max (max (binaryNat a.positive).length (binaryNat a.negative).length) w ≤
      max (B+1) w := by omega
  refine ⟨_,e.regs,Eval.seq he hacc,?_⟩
  unfold cellBudget
  omega

/-- The peek is one physical instruction. Only the presence bit is the
outer loop guard; coefficient zeros are ordinary data. -/
private theorem testTape_eval (regs : Fin 8 → Bool) (a : SignedTotals)
    (tape : List Bool) (w : Nat) :
    Eval testTape 1 (bucketState regs a tape w)
      (bucketState (readRegs regs 0 1 tape.head?) a tape w) := by
  exact .base (.atom _ _)

def loopRegs (regs : Fin 8 → Bool) (tape : List Bool) : Fin 8 → Bool :=
  readRegs regs 0 1 tape.head?

def accumulateCells (a : SignedTotals) (xs : List Int) : SignedTotals :=
  xs.foldl SignedTotals.addInt a

theorem accumulateCells_value (a : SignedTotals) (xs : List Int) :
    (accumulateCells a xs).value = a.value+xs.sum := by
  induction xs generalizing a with
  | nil => simp [accumulateCells]
  | cons x xs ih =>
    change (accumulateCells (a.addInt x) xs).value = a.value + (x+xs.sum)
    rw [ih,SignedTotals.addInt_value]
    omega

/-- One complete suffix loop, with no per-term ownership query.
The absolute reserve includes all unread contributions. -/
theorem loop_eval (regs : Fin 8 → Bool) (a : SignedTotals) (xs : List Int)
    (w B : Nat) (hfit : ∀ z ∈ xs, z.natAbs < 2^w)
    (hmass : a.positive+a.negative+(xs.map Int.natAbs).sum ≤ 2^B) :
    ∃ t rf, Eval (.while 1 (.seq cell testTape)) t
      (bucketState (loopRegs regs (encodeTable w xs)) a (encodeTable w xs) w)
      (bucketState rf (accumulateCells a xs) [] w) ∧
      t ≤ (cellBudget w B+2)*xs.length+1 := by
  induction xs generalizing a regs with
  | nil =>
    refine ⟨1,loopRegs regs [],.while_false ?_,by simp⟩
    simp [bucketState,ready,state,loopRegs,encodeTable,readRegs]
  | cons z xs ih =>
    let tape := encodeTable w (z::xs)
    have htape : tape = encodeCell w z++encodeTable w xs := rfl
    have htest : (bucketState (loopRegs regs tape) a tape w).regs 1 = true := by
      simp [bucketState,ready,state,loopRegs,htape,encodeCell,readRegs]
    have ha : a.positive+a.negative ≤ 2^B := by omega
    obtain ⟨t,rf,hc,ht⟩ :=
      cell_canonical (loopRegs regs tape) a (encodeTable w xs) w B z
        (hfit z (by simp)) ha
    have hnext : (a.addInt z).positive+(a.addInt z).negative+
        (xs.map Int.natAbs).sum ≤ 2^B := by
      have h := SignedTotals.push_mass a (decide (z < 0)) z.natAbs
      change (a.addInt z).positive+(a.addInt z).negative = _ at h
      simp only [List.map_cons,List.sum_cons] at hmass
      omega
    obtain ⟨u,s,hu,huc⟩ := ih (regs := rf) (a := a.addInt z)
      (fun v hv => hfit v (by simp [hv])) hnext
    have hbody := Eval.seq hc (testTape_eval rf (a.addInt z) (encodeTable w xs) w)
    have hloop := Eval.while_true htest hbody hu
    refine ⟨_,s,hloop,?_⟩
    simp only [List.length_cons,Nat.mul_succ]
    omega

/-- Actual compiled direct readout of all admitted cells. Both time and
every physical trace prefix are bounded; the tape and width are supplied
by the producer, not generated by the theorem. -/
theorem execution (regs : Fin 8 → Bool) (a : SignedTotals) (xs : List Int)
    (w B : Nat) (hfit : ∀ z ∈ xs, z.natAbs < 2^w)
    (hmass : a.positive+a.negative+(xs.map Int.natAbs).sum ≤ 2^B) :
    ∃ t rf, Trace program t
      ((bucketState regs a (encodeTable w xs) w).withPC (some program.entry))
      ((bucketState rf (accumulateCells a xs) [] w).withPC none) ∧
      t ≤ (cellBudget w B+2)*xs.length+3 ∧
      (accumulateCells a xs).value = a.value+xs.sum ∧
      ∀ j c, j ≤ t → Trace program j
        ((bucketState regs a (encodeTable w xs) w).withPC (some program.entry)) c →
        dataBits c ≤ stackBits (bucketState regs a (encodeTable w xs) w).stacks+
          (cellBudget w B+2)*xs.length+3 := by
  obtain ⟨t,rf,he,ht⟩ := loop_eval regs a xs w B hfit hmass
  have h := Eval.seq (testTape_eval regs a (encodeTable w xs) w) he
  refine ⟨1+t+1,rf,compiled_halt_trace h 4 0,by omega,
    accumulateCells_value a xs,?_⟩
  intro j c hj hc
  have hs := trace_dataBits program hc
  change dataBits c ≤ stackBits (bucketState regs a (encodeTable w xs) w).stacks+j at hs
  omega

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
#print axioms cell_canonical
#print axioms accumulateCells_value
#print axioms loop_eval
#print axioms execution
#print axioms prefix_space
end GIR.Complexity.DenseOwnedReadout
