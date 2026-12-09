import GIR.Complexity.Machine.CoordinateAddition
import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! P08: physically read both heads of two framed coordinate streams.
The source cursors advance independently, both reversed parser payloads
are transferred into little-endian operand ports, and the rest of each
stream is retained. No list decoding is used by the command. -/
namespace GIR.Complexity.CoordinatePairReader
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := StructuredProgram.State 16 12
abbrev Code := Cmd 16 12
abbrev Ports := RecordPrograms.Ports 16 12

def leftPorts : Ports where
  tag := 14
  present := 15
  found := 13
  source := 8
  payload := 10
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def rightPorts : Ports where
  tag := 14
  present := 15
  found := 13
  source := 9
  payload := 11
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def readHead (p : Ports) (out : Fin 12) : Code :=
  .seq (RecordPrograms.atom (.pop p.source p.tag p.present))
    (.seq (RecordPrograms.reader p)
      (.call (StackRoutines.transferProgram p.payload out p.tag p.present)))

/-- A tagged nonempty record list is read by actual pop, frame reader,
and reversal instructions. The payload is an arbitrary bit word; the
theorem does not assume any numerical meaning or canonicality. -/
theorem readHead_eval (p : Ports) (out : Fin 12) (d : Data)
    (bits tail : List Bool) (hos : out ≠ p.source) (hop : out ≠ p.payload)
    (hsrc : d.stacks p.source = true :: (Encoding.frame bits ++ tail))
    (hp : d.stacks p.payload = []) (ho : d.stacks out = []) :
    ∃ e : Data, Eval (readHead p out) (9*bits.length+8) d e ∧
      e.stacks p.source = tail ∧ e.stacks p.payload = [] ∧
      e.stacks out = bits ∧
      (∀ i : Fin 12, i ≠ p.source → i ≠ p.payload → i ≠ out →
        e.stacks i = d.stacks i) := by
  let v := d.regs p.tag
  let pr := d.regs p.present
  let f := d.regs p.found
  have hstart : RecordPrograms.state p d v pr f
      (true :: (Encoding.frame bits ++ tail)) [] = d :=
    RecordPrograms.state_eq_self p d v pr f _ [] rfl rfl rfl hsrc hp
  let a := RecordPrograms.state p d true true f (Encoding.frame bits ++ tail) []
  let b := RecordPrograms.state p d false true f tail bits.reverse
  have ha := RecordPrograms.pop_eval p d v pr f true (Encoding.frame bits ++ tail) []
  rw [hstart] at ha
  have hb : Eval (RecordPrograms.reader p) (6*bits.length+4) a b := by
    simpa [a,b] using RecordPrograms.reader_eval p d bits tail [] true true f
  have hbp : b.stacks p.payload = bits.reverse := by simp [b]
  have hbo : b.stacks out = [] := by
    rw [show b.stacks out = d.stacks out from
      RecordPrograms.state_stack_frame p d false true f tail bits.reverse out hos hop]
    exact ho
  let e : Data := ⟨readRegs b.regs p.tag p.present none,
    StackRoutines.transferStacks p.payload out b.stacks⟩
  have he : Eval (.call (StackRoutines.transferProgram p.payload out p.tag p.present))
      (3*bits.length+3) b e := by
    have h := ListRegisterProgram.transfer_run p.payload out p.tag p.present
      hop.symm p.tag_ne_present b.regs b.stacks
    rw [hbp,List.length_reverse] at h
    exact .call _ h
  refine ⟨e,?_,?_,?_,?_,?_⟩
  · have hcost : 1+(6*bits.length+4+(3*bits.length+3)) = 9*bits.length+8 := by omega
    rw [← hcost]
    exact ha.seq (hb.seq he)
  · simp [e,StackRoutines.transferStacks,b,p.source_ne_payload,p.source_ne_payload.symm,hos,hos.symm]
  · simp [e,StackRoutines.transferStacks,hop.symm]
  · simp [e,StackRoutines.transferStacks,hbp,hbo,hop]
  · intro i hs hp' hi
    have hframe := RecordPrograms.state_stack_frame p d false true f tail bits.reverse i hs hp'
    simpa [e,StackRoutines.transferStacks,hp',hi] using hframe

def command : Code := .seq (readHead leftPorts 0) (readHead rightPorts 1)

/-- One paired physical iteration. Each input has an actual cons marker;
arbitrary suffixes are preserved, including the next record or list
terminator. The cost includes both frame readers and both reversals. -/
theorem command_eval (d : Data) (x y leftTail rightTail : List Bool)
    (hl : d.stacks 8 = true :: (Encoding.frame x ++ leftTail))
    (hr : d.stacks 9 = true :: (Encoding.frame y ++ rightTail))
    (h0 : d.stacks 0 = []) (h1 : d.stacks 1 = [])
    (h10 : d.stacks 10 = []) (h11 : d.stacks 11 = []) :
    ∃ e : Data, Eval command (9*(x.length+y.length)+16) d e ∧
      e.stacks 0 = x ∧ e.stacks 1 = y ∧
      e.stacks 8 = leftTail ∧ e.stacks 9 = rightTail ∧
      e.stacks 10 = [] ∧ e.stacks 11 = [] ∧
      (∀ i : Fin 12, i ≠ 0 → i ≠ 1 → i ≠ 8 → i ≠ 9 →
        i ≠ 10 → i ≠ 11 → e.stacks i = d.stacks i) := by
  obtain ⟨a,ha,ha8,ha10,ha0,haf⟩ :=
    readHead_eval leftPorts 0 d x leftTail (by decide) (by decide) hl h10 h0
  have ha9 : a.stacks 9 = d.stacks 9 := haf 9 (by decide) (by decide) (by decide)
  have ha11 : a.stacks 11 = [] := (haf 11 (by decide) (by decide) (by decide)).trans h11
  have ha1 : a.stacks 1 = [] := (haf 1 (by decide) (by decide) (by decide)).trans h1
  obtain ⟨e,he,he9,he11,he1,hef⟩ :=
    readHead_eval rightPorts 1 a y rightTail (by decide) (by decide)
      (ha9.trans hr) ha11 ha1
  refine ⟨e,?_,?_,he1,?_,he9,?_,he11,?_⟩
  · have hcost : (9*x.length+8)+(9*y.length+8) = 9*(x.length+y.length)+16 := by omega
    rw [← hcost]
    exact ha.seq he
  · exact (hef 0 (by decide) (by decide) (by decide)).trans ha0
  · exact (hef 8 (by decide) (by decide) (by decide)).trans ha8
  · exact (hef 10 (by decide) (by decide) (by decide)).trans ha10
  · intro i hi0 hi1 hi8 hi9 hi10 hi11
    exact (hef i hi9 hi11 hi1).trans (haf i hi8 hi10 hi0)

open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

def arithmeticRegs : Fin 14 → Fin 16 := Fin.castAdd 2
def arithmeticStacks : Fin 8 → Fin 12 := Fin.castAdd 4

def addPair : Code :=
  liftCommand CoordinateAddition.command 0 2 arithmeticRegs arithmeticStacks

/-- Lift the actual scalar command into the paired reader's fixed layout.
Only output port 2 changes; in particular neither unread stream changes. -/
theorem addPair_eval (d : Data) (hr : ∀ i : Fin 8, 2 ≤ i.val →
    d.stacks (arithmeticStacks i) = []) :
    ∃ t : Nat, ∃ e : Data, Eval addPair t d e ∧
      t ≤ CoordinateAddition.budget (d.stacks 0).length (d.stacks 1).length+1 ∧
      e.stacks = Function.update d.stacks 2
        (binaryNat (BinaryArithmetic.toNat (d.stacks 0) +
          BinaryArithmetic.toNat (d.stacks 1))) := by
  let a := projectState arithmeticRegs arithmeticStacks d
  have hv : ProducerCoefficientMachine.ready a := hr
  obtain ⟨t,b,he,ht,hs,_,_⟩ := CoordinateAddition.command_eval a hv
  let e := embedState arithmeticRegs arithmeticStacks d b
  have he' : Eval addPair (t+1) d e :=
    eval_liftCommand_from_state CoordinateAddition.command 0 2
      arithmeticRegs arithmeticStacks d (Fin.castAdd_injective 14 2)
      (Fin.castAdd_injective 8 4) he
  refine ⟨t+1,e,he',Nat.add_le_add_right ht 1,?_⟩
  funext i
  by_cases hi : i = 2
  · subst i
    have h := embedState_stack arithmeticRegs arithmeticStacks d b
      (Fin.castAdd_injective 8 4) 2
    simpa [e,hs,a,projectState,arithmeticStacks,Function.comp_def] using h
  · rw [Function.update_of_ne hi]
    by_cases h : ∃ j : Fin 8, arithmeticStacks j = i
    · obtain ⟨j,rfl⟩ := h
      have hj : j ≠ 2 := by
        intro h
        subst j
        exact hi rfl
      have hf := embedState_stack arithmeticRegs arithmeticStacks d b
        (Fin.castAdd_injective 8 4) j
      simpa [e,hs,a,projectState,Function.comp_def,hj] using hf
    · exact embedState_stack_frame arithmeticRegs arithmeticStacks d b i h

def readAndAdd : Code := .seq command addPair

/-- An actual paired coordinate step: consume two records and produce
the exact canonical sum. Output framing and operand cleanup are separate
operations, not hidden in this statement. -/
theorem readAndAdd_eval (d : Data) (x y : Nat)
    (leftTail rightTail : List Bool)
    (hl : d.stacks 8 = true :: (Encoding.frame (binaryNat x) ++ leftTail))
    (hr : d.stacks 9 = true :: (Encoding.frame (binaryNat y) ++ rightTail))
    (hwork : ∀ i : Fin 8, d.stacks (arithmeticStacks i) = [])
    (h10 : d.stacks 10 = []) (h11 : d.stacks 11 = []) :
    ∃ t : Nat, ∃ e : Data, Eval readAndAdd t d e ∧
      t ≤ 9*((binaryNat x).length+(binaryNat y).length)+17+
        CoordinateAddition.budget (binaryNat x).length (binaryNat y).length ∧
      e.stacks 0 = binaryNat x ∧ e.stacks 1 = binaryNat y ∧
      e.stacks 2 = binaryNat (x+y) ∧
      e.stacks 8 = leftTail ∧ e.stacks 9 = rightTail ∧
      e.stacks 10 = [] ∧ e.stacks 11 = [] ∧
      (∀ i : Fin 8, 3 ≤ i.val → e.stacks (arithmeticStacks i) = []) := by
  obtain ⟨a,ha,ha0,ha1,ha8,ha9,ha10,ha11,haf⟩ :=
    command_eval d (binaryNat x) (binaryNat y) leftTail rightTail hl hr
      (hwork 0) (hwork 1) h10 h11
  have hready : ∀ i : Fin 8, 2 ≤ i.val → a.stacks (arithmeticStacks i) = [] := by
    intro i hi
    have h0 : arithmeticStacks i ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = 0 at hv
      omega
    have h1 : arithmeticStacks i ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = 1 at hv
      omega
    have hb : (arithmeticStacks i).val < 8 := i.isLt
    have h8 : arithmeticStacks i ≠ 8 := by intro h; rw [h] at hb; omega
    have h9 : arithmeticStacks i ≠ 9 := by intro h; rw [h] at hb; omega
    have h10' : arithmeticStacks i ≠ 10 := by intro h; rw [h] at hb; omega
    have h11' : arithmeticStacks i ≠ 11 := by intro h; rw [h] at hb; omega
    exact (haf _ h0 h1 h8 h9 h10' h11').trans (hwork i)
  obtain ⟨t,e,he,ht,hs⟩ := addPair_eval a hready
  refine ⟨_,e,ha.seq he,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ha0,ha1] at ht
    omega
  · simp [hs,ha0]
  · simp [hs,ha1]
  · simp [hs,ha0,ha1,BatchRecordModel.binaryNat_toNat]
  · simp [hs,ha8]
  · simp [hs,ha9]
  · simp [hs,ha10]
  · simp [hs,ha11]
  · intro i hi
    have hne : arithmeticStacks i ≠ 2 := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = 2 at hv
      omega
    rw [hs,Function.update_of_ne hne]
    exact hready i (by omega)

#print axioms addPair_eval
#print axioms readAndAdd_eval
#print axioms readHead_eval
#print axioms command_eval
end GIR.Complexity.CoordinatePairReader
