import GIR.Complexity.Machine.FixedCoefficientAccess
import GIR.Complexity.Machine.GeographicAccumulator
import GIR.Complexity.Machine.CoarseSimulation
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
    have hlen : (d.stacks 5).length = mag.length+1 := by simp [d,ready,state]
    rw [hlen] at h
    exact .call _ h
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
    · exact (embedState_stack cursorRegs cursorPorts a localOut cursorPorts_inj 2).trans (by simp [localOut,FixedCoefficientCursor.ready,FixedCoefficientCursor.data])
  change Eval _ (5*word.length+3) a b at h2
  let c : Data := ⟨readRegs b.regs 0 1 none, StackRoutines.transferStacks 7 2 b.stacks⟩
  have h3 : Eval (.call (StackRoutines.transferProgram 7 2 0 1))
      (3*(b.stacks 7).length+3) b c :=
    .call _ (ListRegisterProgram.transfer_run 7 2 0 1 (by decide) (by decide) b.regs b.stacks)
  have hbst : b.stacks = (state b.regs pos neg [] [] tail width [] word.reverse).stacks := congrArg StructuredProgram.State.stacks hb
  have hc : c = state c.regs pos neg word [] tail width [] [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    change StackRoutines.transferStacks 7 2 b.stacks i = _
    rw [hbst]
    fin_cases i <;> simp [state,StackRoutines.transferStacks]
  let e := (StructuredProgram.Atom.pop 2 7 1 : StructuredProgram.Atom 8 8).eval c
  have h4 : Eval (atom (.pop 2 7 1)) 1 c e := .base (.atom _ _)
  have hcst : c.stacks = (state c.regs pos neg word [] tail width [] []).stacks := congrArg StructuredProgram.State.stacks hc
  have he : e = state e.regs pos neg mag [] tail width [] [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [e,hcst,state,word,StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr]
  have hsign : e.regs 7 = sign := by
    simp [e,hcst,state,word,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs]
  have hlen : (b.stacks 7).length = word.length := by rw [hbst]; simp [state]
  rw [hlen] at h3
  have h := Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4))
  change Eval extract _ d e at h
  rw [he] at h
  refine ⟨e.regs,?_,hsign⟩
  rw [show 15*(mag.length+1)+12 = (7*(mag.length+1)+5)+(5*word.length+3+(3*word.length+3+1)) by simp [word]; omega]
  exact h

open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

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
    GeographicAccumulator.command_padded localIn a z.natAbs rfl rfl hm rfl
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
  change Eval accumulate (t+1) d e at hacc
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

/-- Discard exactly the unowned prefix by reusing the already-qualified
counted cursor and clear routine. The unary offset must be physically
generated by FixedCoefficientOffset (or an equivalent qualified plan). -/
def discardPrefix : Code :=
  .seq (.call (ProgramLinking.liftProgram FixedCoefficientCursor.program cursorRegs cursorPorts))
    (.call (StackRoutines.clearProgram 7 0 1))

def prefixState (regs : Fin 8 → Bool) (a : SignedTotals)
    (pre tail : List Bool) (w : Nat) : Data :=
  state regs (binaryNat a.positive) (binaryNat a.negative) [] [] (pre++tail)
    (List.replicate (w+1) true) (List.replicate pre.length true) []

set_option maxHeartbeats 2000000 in
theorem discardPrefix_eval (regs : Fin 8 → Bool) (a : SignedTotals)
    (pre tail : List Bool) (w : Nat) :
    ∃ rf, Eval discardPrefix (7*pre.length+6)
      (prefixState regs a pre tail w) (bucketState rf a tail w) := by
  let d := prefixState regs a pre tail w
  let localOut := FixedCoefficientCursor.ready tail 0 (pre.reverse++[])
  have hp : projectState cursorRegs cursorPorts d =
      FixedCoefficientCursor.data (d.regs ∘ cursorRegs) (pre++tail) pre.length [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> rfl
  have ht := StructuredProgram.compiled_halt_trace
    (FixedCoefficientCursor.command_eval (d.regs ∘ cursorRegs) pre tail []) 0 2
  rw [← hp] at ht
  let b := embedState cursorRegs cursorPorts d localOut
  have h1 := eval_call_from_state FixedCoefficientCursor.program cursorRegs cursorPorts d
    cursorRegs_inj cursorPorts_inj ht
  have hb : b = state b.regs (binaryNat a.positive) (binaryNat a.negative) [] []
      tail (List.replicate (w+1) true) [] pre.reverse := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i
    · exact (embedState_stack_frame cursorRegs cursorPorts d localOut 0 (by decide)).trans rfl
    · exact (embedState_stack_frame cursorRegs cursorPorts d localOut 1 (by decide)).trans rfl
    · exact (embedState_stack_frame cursorRegs cursorPorts d localOut 2 (by decide)).trans rfl
    · exact (embedState_stack_frame cursorRegs cursorPorts d localOut 3 (by decide)).trans rfl
    · exact embedState_stack cursorRegs cursorPorts d localOut cursorPorts_inj 0
    · exact (embedState_stack_frame cursorRegs cursorPorts d localOut 5 (by decide)).trans rfl
    · exact embedState_stack cursorRegs cursorPorts d localOut cursorPorts_inj 1
    · exact (embedState_stack cursorRegs cursorPorts d localOut cursorPorts_inj 2).trans
        (by simp [localOut,FixedCoefficientCursor.ready,FixedCoefficientCursor.data])
  change Eval _ (5*pre.length+3) d b at h1
  let e : Data := ⟨readRegs b.regs 0 1 none,StackRoutines.clearStacks 7 b.stacks⟩
  have h2 : Eval (.call (StackRoutines.clearProgram 7 0 1))
      (2*(b.stacks 7).length+3) b e :=
    .call _ (ListRegisterProgram.clear_run 7 0 1 b.regs b.stacks)
  have hbst : b.stacks = (state b.regs (binaryNat a.positive) (binaryNat a.negative)
      [] [] tail (List.replicate (w+1) true) [] pre.reverse).stacks :=
    congrArg StructuredProgram.State.stacks hb
  have he : e = bucketState e.regs a tail w := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    change StackRoutines.clearStacks 7 b.stacks i = _
    rw [hbst]
    fin_cases i <;> simp [StackRoutines.clearStacks,bucketState,ready,state]
  have hlen : (b.stacks 7).length = pre.length := by rw [hbst]; simp [state]
  rw [hlen] at h2
  have h := Eval.seq h1 h2
  change Eval discardPrefix _ d e at h
  rw [he] at h
  refine ⟨e.regs,?_⟩
  rw [show 7*pre.length+6 = (5*pre.length+3)+(2*pre.length+3) by omega]
  exact h

/-- Consume a complete coefficient table with its unowned-prefix offset.
No term serialization, owner cursor, or batch stream is involved. -/
def tableCommand : Code := .seq discardPrefix command
def tableProgram := compiled tableCommand 4 0

/-- Native command proof, used directly by the macro backend. -/
theorem table_eval (regs : Fin 8 → Bool) (a : SignedTotals)
    (pre owned : List Int) (w B : Nat)
    (hfit : ∀ z ∈ owned, z.natAbs < 2^w)
    (hmass : a.positive+a.negative+(owned.map Int.natAbs).sum ≤ 2^B) :
    ∃ t rf, Eval tableCommand t
      (prefixState regs a (encodeTable w pre) (encodeTable w owned) w)
      (bucketState rf (accumulateCells a owned) [] w) ∧
      t ≤ 7*(pre.length*(w+1))+(cellBudget w B+2)*owned.length+8 := by
  obtain ⟨r,hpre⟩ := discardPrefix_eval regs a (encodeTable w pre) (encodeTable w owned) w
  obtain ⟨t,rf,he,ht⟩ := loop_eval r a owned w B hfit hmass
  have hread := Eval.seq (testTape_eval r a (encodeTable w owned) w) he
  have h := Eval.seq hpre hread
  have hlen := encodeTable_length w pre
  refine ⟨(7*(encodeTable w pre).length+6)+(1+t),rf,h,by omega⟩

/-- Semantic input boundary of the actual readout. Width and offset
words are explicitly part of the representation, not host operations. -/
def ownedInput (regs : Fin 8 → Bool) (a : SignedTotals)
    (c axis w : Nat) (xs : Array Int) : Data :=
  state regs (binaryNat a.positive) (binaryNat a.negative) [] []
    (encodeTable w xs.toList) (List.replicate (w+1) true)
    (List.replicate ((cells c axis-(c+1))*(w+1)) true) []

def ownedCost (c axis w B : Nat) : Nat :=
  7*((cells c axis-(c+1))*(w+1))+(cellBudget w B+2)*(c+1)+8

/-- The array producer supplies one complete bounded coefficient table.
Its existing mass reservation discharges the readout's width and
remaining-contribution conditions. The initial unary prefix offset is
still an explicit input to this service, not free preparation. -/
theorem owned_eval (regs : Fin 8 → Bool) (a : SignedTotals)
    (c axis w B : Nat) (xs : Array Int) (hsize : xs.size = cells c axis)
    (hfit : arrayMass xs < 2^w)
    (hmass : a.positive+a.negative+arrayMass xs ≤ 2^B) :
    ∃ t rf, Eval tableCommand t (ownedInput regs a c axis w xs)
      (bucketState rf (accumulateCells a (ownedSuffix c axis xs)) [] w) ∧
      t ≤ ownedCost c axis w B ∧
      (accumulateCells a (ownedSuffix c axis xs)).value =
        a.value+ownedTable c axis (arrayTable c axis xs) := by
  let b := cells c axis-(c+1)
  let pre := xs.toList.take b
  let owned := ownedSuffix c axis xs
  have hpre : pre.length = b := by
    simp [pre,b,hsize,Nat.min_eq_left (Nat.sub_le _ _)]
  have howned : owned.length = c+1 := ownedSuffix_length c axis xs hsize
  have hsplit : pre++owned = xs.toList := List.take_append_drop _ _
  have hmag : ∀ z ∈ owned, z.natAbs < 2^w := by
    intro z hz
    have hz' : z ∈ xs.toList := List.mem_of_mem_drop hz
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hz'
    have hidx : i < xs.size := by simpa using hi
    have hv : arrayRead xs i = z := by
      unfold arrayRead
      rw [Array.getElem?_eq_getElem hidx, Option.getD_some, ← Array.getElem_toList hi,he]
    rw [← hv]
    exact coefficient_fits xs i w hidx hfit
  have hm := ownedSuffix_mass c axis xs
  have hbudget : a.positive+a.negative+(owned.map Int.natAbs).sum ≤ 2^B := by
    change a.positive+a.negative+((ownedSuffix c axis xs).map Int.natAbs).sum ≤ _
    omega
  obtain ⟨t,rf,he,hcost⟩ :=
    table_eval regs a pre owned w B hmag hbudget
  have henc : encodeTable w pre++encodeTable w owned = encodeTable w xs.toList := by
    rw [← hsplit]
    simp [encodeTable,List.flatMap_append]
  have hstart : prefixState regs a (encodeTable w pre) (encodeTable w owned) w =
      ownedInput regs a c axis w xs := by
    simp only [prefixState,ownedInput,henc,encodeTable_length,hpre,b]
  rw [hstart] at he
  rw [hpre,howned] at hcost
  refine ⟨t,rf,he,?_,?_⟩
  · exact hcost
  · rw [accumulateCells_value,ownedSuffix_value c axis xs hsize]

/-- One dimension bounds the complete native readout cost. This is
only arithmetic on explicit measured bounds. -/
theorem ownedCost_le (c axis w B X : Nat)
    (hX : 1 ≤ X) (hD : cells c axis ≤ X) (hw : w+1 ≤ X) (hB : B+1 ≤ X) :
    ownedCost c axis w B ≤ CoarseSimulation.localAllowance 150 2 X := by
  have hc : c+1 ≤ X := (cells_base_le c axis).trans hD
  have hb : cells c axis-(c+1) ≤ X := (Nat.sub_le _ _).trans hD
  have hmax : max (B+1) w ≤ X := by omega
  have hcell : cellBudget w B+2 ≤ 128*X := by
    unfold cellBudget
    omega
  have hpre := Nat.mul_le_mul hb hw
  have hread := Nat.mul_le_mul hcell hc
  have hq : 1 ≤ X*X := Nat.mul_pos (by omega) (by omega)
  rw [show 128*X*X = 128*(X*X) by ac_rfl] at hread
  unfold ownedCost CoarseSimulation.localAllowance
  rw [Nat.pow_two]
  omega

/-- Admit the real native readout as one existing backend macro.
This is the interface consumed by a semantic CostedPlan.ofBlock adapter;
the producer need not reason about the cursor's physical layout. -/
theorem owned_macro (regs : Fin 8 → Bool) (a : SignedTotals)
    (c axis w B X : Nat) (xs : Array Int) (hsize : xs.size = cells c axis)
    (hfit : arrayMass xs < 2^w)
    (hmass : a.positive+a.negative+arrayMass xs ≤ 2^B)
    (hX : 1 ≤ X) (hD : cells c axis ≤ X) (hw : w+1 ≤ X) (hB : B+1 ≤ X) :
    ∃ t rf, CoarseSimulation.MacroCmd.Run (CoarseSimulation.localAllowance 150 2 X)
      (.block tableCommand) 1 t (ownedInput regs a c axis w xs)
      (bucketState rf (accumulateCells a (ownedSuffix c axis xs)) [] w) ∧
      (accumulateCells a (ownedSuffix c axis xs)).value =
        a.value+ownedTable c axis (arrayTable c axis xs) := by
  obtain ⟨t,rf,he,ht,hv⟩ := owned_eval regs a c axis w B xs hsize hfit hmass
  exact ⟨t,rf,.block he (ht.trans (ownedCost_le c axis w B X hX hD hw hB)),hv⟩

/-- Single compiled execution and generic all-prefix space consequence
of the same native contract. -/
theorem owned_execution (regs : Fin 8 → Bool) (a : SignedTotals)
    (c axis w B : Nat) (xs : Array Int) (hsize : xs.size = cells c axis)
    (hfit : arrayMass xs < 2^w)
    (hmass : a.positive+a.negative+arrayMass xs ≤ 2^B) :
    let d := ownedInput regs a c axis w xs
    ∃ t rf, Trace tableProgram t (d.withPC (some tableProgram.entry))
      ((bucketState rf (accumulateCells a (ownedSuffix c axis xs)) [] w).withPC none) ∧
      t ≤ ownedCost c axis w B+1 ∧
      (accumulateCells a (ownedSuffix c axis xs)).value =
        a.value+ownedTable c axis (arrayTable c axis xs) ∧
      ∀ j cfg, j ≤ t → Trace tableProgram j (d.withPC (some tableProgram.entry)) cfg →
        dataBits cfg ≤ stackBits d.stacks+ownedCost c axis w B+1 := by
  dsimp only
  obtain ⟨t,rf,he,ht,hv⟩ := owned_eval regs a c axis w B xs hsize hfit hmass
  refine ⟨t+1,rf,compiled_halt_trace he 4 0,by omega,hv,?_⟩
  intro j cfg hj hc
  have hs := trace_dataBits tableProgram hc
  change dataBits cfg ≤ stackBits (ownedInput regs a c axis w xs).stacks+j at hs
  omega

#print axioms owned_eval
#print axioms ownedCost_le
#print axioms owned_macro
#print axioms owned_execution

#print axioms discardPrefix_eval
#print axioms table_eval
#print axioms extract_eval
#print axioms cell_canonical
#print axioms accumulateCells_value
#print axioms loop_eval
end GIR.Complexity.DenseOwnedReadout
