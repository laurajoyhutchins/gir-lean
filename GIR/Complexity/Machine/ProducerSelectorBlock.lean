import GIR.Complexity.Machine.ProducerSelectorRoute
import GIR.Complexity.Machine.ProducerArchiveCopy
import OAI.Algorithms.SubexponentialSAT.RecordPrograms

/-! Construct both selector lists for one actual block/key from the
unfiltered slot records. A row contains the slot mask and unary variable
ID only. The source archive is visited in reverse slot order so the
existing frame writer's prepend operations restore original order.
The key mask and unary axis are retained across all slot visits. -/
namespace GIR.Complexity.ProducerSelectorBlock
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open GIR.Geography GIR.RobustRetrieval
open ProducerControl (radixWord copyWord copyWordResult copyWord_eval copyWord_output copyWord_stack_frame)

abbrev Data := State 15 12
abbrev Code := Cmd 15 12

def outer : RecordPrograms.Ports 15 12 where
  tag := 12
  present := 13
  found := 14
  source := 11
  payload := 7
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def inner : RecordPrograms.Ports 15 12 where
  tag := 9
  present := 10
  found := 11
  source := 6
  payload := 3
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def copyPorts : ProducerControl.Ports 15 12 := ⟨9,10,0,1,0,1,2⟩
def routeRegs : Fin 12 → Fin 15 := Fin.castAdd 3
def routeStacks : Fin 6 → Fin 12 := Fin.castAdd 6
theorem routeRegs_inj : Function.Injective routeRegs := Fin.castAdd_injective 12 3
theorem routeStacks_inj : Function.Injective routeStacks := Fin.castAdd_injective 6 6

def transfer (src dst : Fin 12) : Code := .call (StackRoutines.transferProgram src dst 9 10)
def atom (a : StructuredProgram.Atom 15 12) : Code := .base (.atom a)
def readField : Code := .seq (atom (.pop 6 9 10)) (RecordPrograms.reader inner)
def readSlot : Code := ProducerControl.seqs [transfer 7 6,readField,transfer 3 1,readField,
  atom (.pop 6 9 10),copyWord copyPorts 8 0 10,copyWord copyPorts 9 2 10]
def route : Code := liftCommand ProducerSelectorRoute.command 0 4 routeRegs routeStacks
def callback : Code := .seq readSlot route
def command : Code := RecordPrograms.iterate outer callback

def payload (s : Slot) : List Bool := encodeRecords [s.mask,radixWord s.edge.2]
def source (b : List Slot) : List Bool := encodeRecords (b.reverse.map payload)

def Invariant (u : Mask) (axis : Nat) (d : Data) : Prop :=
  d.stacks 8 = u ∧ d.stacks 9 = radixWord axis ∧
  (∀ i : Fin 12, i.val < 4 → d.stacks i = []) ∧
  d.stacks 6 = [] ∧ d.stacks 7 = [] ∧ d.stacks 10 = []

def Accumulators (l r : List Nat) (d : Data) : Prop :=
  d.stacks 4 = encodeRecords (l.map radixWord) ∧ d.stacks 5 = encodeRecords (r.map radixWord)

/-- Exact two-field loader with a framed inner terminator left in place. -/
theorem readField_eval (bits tail : List Bool) (d : Data)
    (hs : d.stacks 6 = true::(Encoding.frame bits++tail)) (hp : d.stacks 3 = []) :
    Eval readField (6*bits.length+5) d
      (RecordPrograms.state inner d false true (d.regs 11) tail bits.reverse) := by
  let v := d.regs 9
  let p := d.regs 10
  let f := d.regs 11
  have hself := RecordPrograms.state_eq_self inner d v p f
    (true::(Encoding.frame bits++tail)) [] rfl rfl rfl hs hp
  have hpop := RecordPrograms.pop_eval inner d v p f true (Encoding.frame bits++tail) []
  rw [hself] at hpop
  have hread := RecordPrograms.reader_eval inner d bits tail [] true true f
  rw [List.append_nil] at hread
  have he := hpop.seq hread
  rw [show 1+(6*bits.length+4) = 6*bits.length+5 by omega] at he
  exact he

def loadCost (u : Mask) (axis : Nat) (s : Slot) : Nat :=
  3*(payload s).length+3+(6*s.mask.length+5)+(3*s.mask.length+3)+
    (6*(s.edge.2+1)+5)+1+(7*u.length+5)+(7*(axis+1)+5)

def slotCost (u : Mask) (axis : Nat) (s : Slot) : Nat :=
  loadCost u axis s + (12*u.length+5*(s.edge.2+1)+16)

/-- Actual callback contract at the inner serialized slot boundary.
This statement is used for the full measured scan; its proof must
account for every field load and retained key/axis copy. -/
def SlotContract (u : Mask) (axis : Nat) (B : Nat) : Prop :=
  ∀ (s : Slot) (l r : List Nat) (tail : List Bool) (d : Data),
    u.length = s.mask.length → axis < u.length →
    slotCost u axis s ≤ B →
    d.stacks 7 = (payload s).reverse → d.stacks 11 = tail →
    d.stacks 8 = u → d.stacks 9 = radixWord axis →
    (∀ i : Fin 12, i.val < 4 → d.stacks i = []) →
    d.stacks 6 = [] → d.stacks 10 = [] →
    d.regs 14 = false → Accumulators l r d →
    ∃ t e, t ≤ B ∧ Eval callback t d e ∧
      e.stacks 11 = tail ∧ e.regs 14 = false ∧ Invariant u axis e ∧
      Accumulators (ProducerSelectorRoute.step u axis (l,r) s).1
        (ProducerSelectorRoute.step u axis (l,r) s).2 e

#print axioms readField_eval
end GIR.Complexity.ProducerSelectorBlock
