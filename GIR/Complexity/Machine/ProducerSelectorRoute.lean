import GIR.Complexity.Machine.ProducerSelectorMask
import GIR.Complexity.Machine.ProducerFrameMachine
import GIR.Complexity.Machine.ProducerLocalCheckSpec
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Route each genuine slot occurrence to one of two physical framed
selector accumulators. The payload is a reversed unary variable ID,
not a truth value or a precomputed selection decision. The caller visits
the block in reverse slot order, so prepending preserves original order. -/
namespace GIR.Complexity.ProducerSelectorRoute
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open GIR.Geography GIR.RobustRetrieval
open ProducerControl (radixWord)
open SubexpNormalizeProgram (filterState)

abbrev Data := State 12 6
abbrev Code := Cmd 12 6

def scanRegs : Fin 9 → Fin 12 := Fin.castAdd 3
def scanStacks : Fin 3 → Fin 6 := Fin.castAdd 3
def writerRegs : Fin 3 → Fin 12 := ![9,10,11]
def writerStacks (dst : Fin 6) : Fin 4 → Fin 6 := ![0,1,dst,3]
theorem scanRegs_inj : Function.Injective scanRegs := Fin.castAdd_injective 9 3
theorem scanStacks_inj : Function.Injective scanStacks := Fin.castAdd_injective 3 3
theorem writerRegs_inj : Function.Injective writerRegs := by decide
theorem writerStacks_inj (dst : Fin 6) (h : dst = 4 ∨ dst = 5) :
    Function.Injective (writerStacks dst) := by
  rcases h with rfl|rfl <;> decide

def scan : Code :=
  liftCommand (.base ProducerSelectorMask.command) 0 0 scanRegs scanStacks
def emit (dst : Fin 6) : Code :=
  liftCommand ProducerFrameMachine.recordCons 3 2 writerRegs (writerStacks dst)
def discard : Code := .call (StackRoutines.clearProgram 3 9 10)
def route : Code := .ite 4 (.ite 5 (emit 5) (emit 4)) discard
def command : Code := .seq scan route

def prepend (bits out : List Bool) : List Bool := true::(Encoding.frame bits++out)

/-- Emit the actual payload on exactly one output port, preserving the
other accumulator and every stack other than the payload/destination. -/
theorem emit_eval (dst : Fin 6) (hd : dst = 4 ∨ dst = 5)
    (bits : List Bool) (d : Data) (hp : d.stacks 3 = bits.reverse) :
    ∃ e, Eval (emit dst) (5*bits.length+8) d e ∧
      e.stacks 3 = [] ∧ e.stacks dst = prepend bits (d.stacks dst) ∧
      (∀ i, i ≠ dst → i ≠ 3 → e.stacks i = d.stacks i) := by
  let v := d.regs 9
  let p := d.regs 10
  let f := d.regs 11
  have hproj : projectState writerRegs (writerStacks dst) d =
      filterState v p f (d.stacks 0) (d.stacks 1) (d.stacks dst) bits.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · exact hp
  have hw := ProducerFrameMachine.recordCons_eval bits (d.stacks 0) (d.stacks 1) (d.stacks dst) v p f
  rw [← hproj] at hw
  let out := filterState true false f (d.stacks 0) (d.stacks 1) (prepend bits (d.stacks dst)) []
  let e := embedState writerRegs (writerStacks dst) d out
  have hinj := writerStacks_inj dst hd
  have he := eval_liftCommand_from_state ProducerFrameMachine.recordCons 3 2
    writerRegs (writerStacks dst) d writerRegs_inj hinj hw
  refine ⟨e,?_,?_,?_,?_⟩
  · simpa [emit, e, out, ProducerFramingBudget.recordWriteSteps, prepend, Nat.add_assoc] using he
  · exact embedState_stack writerRegs (writerStacks dst) d out hinj 3
  · exact embedState_stack writerRegs (writerStacks dst) d out hinj 2
  · intro i hi h3
    by_cases h0 : i = 0
    · subst i
      exact embedState_stack writerRegs (writerStacks dst) d out hinj 0
    by_cases h1 : i = 1
    · subst i
      exact embedState_stack writerRegs (writerStacks dst) d out hinj 1
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    fin_cases j
    · exact h0 hj.symm
    · exact h1 hj.symm
    · exact hi hj.symm
    · exact h3 hj.symm

/-- Rejection consumes the temporary ID, not either accumulator.
Acceptance emits exactly once, on the side obtained by the mask scan. -/
theorem route_eval (bits : List Bool) (eligible right : Bool) (d : Data)
    (hp : d.stacks 3 = bits.reverse)
    (he : d.regs 4 = eligible) (hr : d.regs 5 = right) :
    ∃ t e, t ≤ 5*bits.length+10 ∧ Eval route t d e ∧
      e.stacks 3 = [] ∧
      e.stacks 4 = (if eligible && !right then prepend bits (d.stacks 4) else d.stacks 4) ∧
      e.stacks 5 = (if eligible && right then prepend bits (d.stacks 5) else d.stacks 5) ∧
      (∀ i : Fin 6, i.val < 3 → e.stacks i = d.stacks i) := by
  cases eligible with
  | false =>
    let e : Data := ⟨readRegs d.regs 9 10 none,StackRoutines.clearStacks 3 d.stacks⟩
    have hc : Eval discard (2*(d.stacks 3).length+3) d e :=
      .call _ (ListRegisterProgram.clear_run 3 9 10 d.regs d.stacks)
    have hlen : (d.stacks 3).length = bits.length := by rw [hp,List.length_reverse]
    refine ⟨_,e,?_,.ite_false he hc,StackRoutines.clearStacks_src 3 d.stacks,?_,?_,?_⟩
    · omega
    · exact StackRoutines.clearStacks_frame 3 4 d.stacks (by decide)
    · exact StackRoutines.clearStacks_frame 3 5 d.stacks (by decide)
    · intro i hi
      exact StackRoutines.clearStacks_frame 3 i d.stacks (by intro h; subst i; omega)
  | true =>
    cases right with
    | false =>
      obtain ⟨e,hwrite,hp',h4,hf⟩ := emit_eval 4 (Or.inl rfl) bits d hp
      refine ⟨_,e,by omega,.ite_true he (.ite_false hr hwrite),hp',?_,?_,?_⟩
      · simpa using h4
      · simpa using hf 5 (by decide) (by decide)
      · intro i hi
        exact hf i (by intro h; subst i; omega) (by intro h; subst i; omega)
    | true =>
      obtain ⟨e,hwrite,hp',h5,hf⟩ := emit_eval 5 (Or.inr rfl) bits d hp
      refine ⟨_,e,by omega,.ite_true he (.ite_true hr hwrite),hp',?_,?_,?_⟩
      · simpa using hf 4 (by decide) (by decide)
      · simpa using h5
      · intro i hi
        exact hf i (by intro h; subst i; omega) (by intro h; subst i; omega)

structure Ready (key slot : Mask) (axis j : Nat) (d : Data) : Prop where
  key : d.stacks 0 = key
  slot : d.stacks 1 = slot
  axis : d.stacks 2 = radixWord axis
  payload : d.stacks 3 = (radixWord j).reverse

/-- Full measured slot route, including the scan and variable-ID writer.
The returned accumulators contain the original slot's ID, never a
host-supplied eligible index or a deduplicated set. -/
theorem command_eval (key slot : Mask) (axis j : Nat) (d : Data)
    (hl : key.length = slot.length) (ha : axis < key.length)
    (h : Ready key slot axis j d) :
    ∃ t e, t ≤ 12*key.length+5*(j+1)+15 ∧ Eval command t d e ∧
      (∀ i : Fin 6, i.val < 4 → e.stacks i = []) ∧
      e.stacks 4 = (if disjoint key slot && !slot[axis]! then prepend (radixWord j) (d.stacks 4) else d.stacks 4) ∧
      e.stacks 5 = (if disjoint key slot && slot[axis]! then prepend (radixWord j) (d.stacks 5) else d.stacks 5) := by
  let r := d.regs ∘ scanRegs
  have hp : projectState scanRegs scanStacks d = ProducerSelectorMask.state r key slot (radixWord axis) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> first | exact h.key | exact h.slot | exact h.axis
  obtain ⟨q,hq,hdis,hside⟩ := ProducerSelectorMask.command_eval r key slot axis hl ha
  have hbase : Eval (.base ProducerSelectorMask.command) (12*key.length+4)
      (projectState scanRegs scanStacks d) (ProducerSelectorMask.ready q [] [] []) := by
    rw [hp]
    exact .base hq
  let out := ProducerSelectorMask.ready q [] [] []
  let a := embedState scanRegs scanStacks d out
  have hs := eval_liftCommand_from_state (.base ProducerSelectorMask.command) 0 0
    scanRegs scanStacks d scanRegs_inj scanStacks_inj hbase
  have az (i : Fin 3) : a.stacks (scanStacks i) = [] := by
    rw [embedState_stack scanRegs scanStacks d out scanStacks_inj i]
    fin_cases i <;> rfl
  have af (i : Fin 6) (hi : 3 ≤ i.val) : a.stacks i = d.stacks i := by
    apply embedState_stack_frame
    rintro ⟨k,hk⟩
    have ht : (scanStacks k).val < 3 := k.isLt
    rw [hk] at ht
    omega
  have a4 : a.regs 4 = disjoint key slot := by
    have hreg := embedState_register scanRegs scanStacks d out scanRegs_inj 4
    exact hreg.trans hdis
  have a5 : a.regs 5 = slot[axis]! := by
    have hreg := embedState_register scanRegs scanStacks d out scanRegs_inj 5
    exact hreg.trans hside
  obtain ⟨u,e,hu,he,e3,e4,e5,ef⟩ := route_eval (radixWord j) (disjoint key slot) slot[axis]! a
    ((af 3 (by decide)).trans h.payload) a4 a5
  have hlen : (radixWord j).length = j+1 := by simp [radixWord]
  rw [hlen] at hu
  refine ⟨_,e,by omega,hs.seq he,?_,?_,?_⟩
  · intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      fin_cases i <;> simp_all
    rcases hc with rfl|rfl|rfl|rfl
    · exact (ef 0 (by decide)).trans (az 0)
    · exact (ef 1 (by decide)).trans (az 1)
    · exact (ef 2 (by decide)).trans (az 2)
    · exact e3
  · rw [af 4 (by decide)] at e4
    exact e4
  · rw [af 5 (by decide)] at e5
    exact e5

/-- Reverse slot traversal and physical prepending preserve every
occurrence in the original block order. No Nodup hypothesis is needed. -/
def step (u : Mask) (axis : Nat) (acc : List Nat × List Nat) (s : Slot) :
    List Nat × List Nat :=
  if disjoint u s.mask then
    if s.mask[axis]! then (acc.1,s.edge.2::acc.2)
    else (s.edge.2::acc.1,acc.2)
  else acc

theorem reverseFold (b : List Slot) (u : Mask) (axis : Nat) (l r : List Nat) :
    b.reverse.foldl (step u axis) (l,r) =
      (ProducerLocalCheckSpec.ids b u axis false++l,
       ProducerLocalCheckSpec.ids b u axis true++r) := by
  induction b generalizing l r with
  | nil => rfl
  | cons s b ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    cases hd : disjoint u s.mask <;> cases hs : s.mask[axis]! <;>
      simp only [List.foldl_cons,List.foldl_nil,step,ProducerLocalCheckSpec.ids,List.filter_cons,hd,hs,
        Bool.false_beq,Bool.true_beq,Bool.and_false,Bool.and_true,Bool.false_eq_true,
        Bool.not_false,Bool.not_true,ite_true,ite_false,List.map_cons,List.cons_append]

#print axioms emit_eval
#print axioms route_eval
#print axioms command_eval
#print axioms reverseFold
end GIR.Complexity.ProducerSelectorRoute
