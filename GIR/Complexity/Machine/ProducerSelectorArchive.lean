import GIR.Complexity.Machine.ProducerSelectorBlockLoad
import GIR.Complexity.Machine.ProducerSelectorFlags
import GIR.Complexity.Machine.ProducerCoordinateColumn
import GIR.Complexity.Machine.ProducerFieldLoader

/-! Construct the actual selected guard archive from unfiltered prepared
block/key records. The source is independent of axis, color and assignment.
Each record contains a key, all slot occurrences, and both full labels.
A fixed command selects the coordinate with the live axis digit, compares
against the live color word, and physically emits the three guard fields.
There is no per-axis or per-color precomputed selector table. -/
namespace GIR.Complexity.ProducerSelectorArchive
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ProducerControl (radixWord seqs)

abbrev Data := State 19 20
abbrev Code := Cmd 19 20

def labelRows (b : List Slot) : List (List Bool) :=
  match b.head? with
  | none => []
  | some s => [encodeRecords (s.labels.2.map binaryNat),
               encodeRecords (s.labels.1.map binaryNat)]

def fields (b : List Slot) (u : Mask) : List (List Bool) :=
  [u,ProducerSelectorBlock.source b,encodeRecords (labelRows b)]

def inputs (p : Prepared) : List (List Slot × Mask) :=
  p.blocks.flatMap fun b => p.keys.map fun u => (b,u)

def source (p : Prepared) : List Bool :=
  encodeRecords ((inputs p).flatMap fun (b,u) => fields b u)

def inputRows (p : Prepared) (axis color : Nat) : List ProducerLocalCheckSpec.CheckRow :=
  (inputs p).map fun (b,u) => ProducerLocalCheckSpec.row b u axis color

theorem inputRows_eq (p : Prepared) (axis color : Nat) :
    (inputRows p axis color).reverse = ProducerLocalCheckSpec.rows p axis color := by
  unfold inputRows inputs ProducerLocalCheckSpec.rows
  rw [List.map_flatMap]
  simp only [List.map_map,Function.comp_def]

/-- The source serializer contains neither eligibility decisions nor
geographic comparisons. All key/slot multiplicities are explicit. -/
theorem input_length (p : Prepared) :
    (inputs p).length = p.blocks.length*p.keys.length := by
  have h := ProducerLocalCheckSpec.rows_length p 0 0
  rw [← inputRows_eq] at h
  simpa [inputRows] using h

def ports : RecordPrograms.Ports 19 20 where
  tag := 15
  present := 16
  found := 17
  source := 17
  payload := 18
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def blockRegs : Fin 15 → Fin 19 := Fin.castAdd 4
def blockStacks : Fin 12 → Fin 20 := Fin.castAdd 8
def colRegs : Fin 8 → Fin 19 := Fin.castAdd 11
def colStacks : Fin 8 → Fin 20 := ![0,1,2,3,6,7,8,19]
def flagRegs : Fin 7 → Fin 19 := Fin.castAdd 12
def flagStacks : Fin 7 → Fin 20 := ![0,1,12,2,3,13,6]
def frameRegs : Fin 3 → Fin 19 := ![15,16,17]
def frameStacks : Fin 6 → Fin 20 := ![5,4,13,14,15,16]

theorem blockRegs_inj : Function.Injective blockRegs := Fin.castAdd_injective 15 4
theorem blockStacks_inj : Function.Injective blockStacks := Fin.castAdd_injective 12 8
theorem colRegs_inj : Function.Injective colRegs := Fin.castAdd_injective 8 11
theorem colStacks_inj : Function.Injective colStacks := by decide
theorem flagRegs_inj : Function.Injective flagRegs := Fin.castAdd_injective 7 12
theorem flagStacks_inj : Function.Injective flagStacks := by decide
theorem frameRegs_inj : Function.Injective frameRegs := by decide
theorem frameStacks_inj : Function.Injective frameStacks := by decide

def atom (a : StructuredProgram.Atom 19 20) : Code := .base (.atom a)
def clear (i : Fin 20) : Code := .call (StackRoutines.clearProgram i 15 16)
def load (i : Fin 20) : Code := ProducerFieldLoader.readField ports i
def initWord (i : Fin 20) : Code := .seq (atom (.set 15 false)) (atom (.push i 15))
def copyPorts : ProducerControl.Ports 19 20 := ⟨15,16,17,18,0,1,2⟩
def block : Code := liftCommand ProducerSelectorBlock.command 11 4 blockRegs blockStacks
def column : Code := liftCommand ProducerCoordinateColumn.command 0 0 colRegs colStacks
def occupied : Code := liftCommand ProducerSelectorFlags.command 0 5 flagRegs flagStacks
def empty : Code := .seq (atom (.pop 0 15 16))
  (liftCommand ProducerSelectorFlags.emptyFlags 0 5 flagRegs flagStacks)
def flags : Code := .seq (atom (.peek 0 18 16)) (.ite 18 occupied empty)
def frame : Code := liftCommand ProducerCheckRowFrame.command 0 3 frameRegs frameStacks
def peek : Code := atom (.peek 17 18 16)

def rowCommand : Code :=
  seqs [load 8,load 11,initWord 4,initWord 5,block,clear 8,
    load 0,ProducerControl.copyWord copyPorts 9 2 10,initWord 19,
    column,clear 2,flags,frame,peek]

def loop : Code := .while 18 rowCommand

/-- The raw cursor is disposable. The axis and reversed binary color
are retained, and stack 14 is the completed reverse-row archive. -/
def command : Code := seqs [initWord 14,peek,loop,atom (.pop 17 15 16)]

def work : List (Fin 20) := [0,1,2,3,4,5,6,7,8,10,11,13,15,16,18,19]

structure Ready (axis color : Nat) (rs : List (List Slot × Mask))
    (acc : List (List Bool)) (d : Data) : Prop where
  source : d.stacks 17 = encodeRecords (rs.flatMap fun (b,u) => fields b u)
  axisWord : d.stacks 9 = radixWord axis
  colorWord : d.stacks 12 = (binaryNat color).reverse
  archive : d.stacks 14 = encodeRecords acc
  workspace : ∀ i ∈ work, d.stacks i = []
  guard : d.regs 18 = !rs.isEmpty

def Admitted (axis : Nat) (b : List Slot) (u : Mask) : Prop :=
  axis < u.length ∧ (∀ s ∈ b, u.length = s.mask.length) ∧
  ∀ s ∈ b, axis < s.labels.1.length ∧ axis < s.labels.2.length

def labelCoords (b : List Slot) (axis : Nat) : List (List Bool) :=
  match b.head? with
  | none => []
  | some s => ProducerSelectorFlags.labels s.labels.1[axis]! s.labels.2[axis]!

theorem labels_valid (b : List Slot) (u : Mask) (axis : Nat)
    (h : Admitted axis b u) :
    ∀ bits ∈ labelRows b, ProducerCoordinateColumn.ValidRow axis bits := by
  cases b with
  | nil => simp [labelRows]
  | cons s bs =>
    intro bits hb
    have hs := h.2.2 s (by simp)
    simp only [labelRows,List.head?_cons,List.mem_cons,List.mem_nil_iff,or_false] at hb
    rcases hb with rfl|rfl
    · exact ProducerCoordinateColumn.valid_encoded (s.labels.2.map binaryNat) axis (by simpa using hs.2)
    · exact ProducerCoordinateColumn.valid_encoded (s.labels.1.map binaryNat) axis (by simpa using hs.1)

theorem label_pick (b : List Slot) (u : Mask) (axis : Nat)
    (h : Admitted axis b u) :
    (labelRows b).map (ProducerCoordinateColumn.pick axis) = labelCoords b axis := by
  cases b with
  | nil => rfl
  | cons s bs =>
    have hs := h.2.2 s (by simp)
    simp only [labelRows,labelCoords,List.head?_cons,ProducerSelectorFlags.labels,List.map_cons,List.map_nil]
    rw [ProducerCoordinateColumn.pick_encoded_at _ _ (by simpa using hs.2),
      ProducerCoordinateColumn.pick_encoded_at _ _ (by simpa using hs.1)]
    simp [List.getElem_map,getElem!_pos _ _ hs.1,getElem!_pos _ _ hs.2]

def rowCost (axis color : Nat) (b : List Slot) (u : Mask) : Nat :=
  (9*u.length+8)+(9*(ProducerSelectorBlock.source b).length+8)+4+
    (4+RecordPrograms.budget (ProducerSelectorBlock.cost u axis) (b.reverse.map ProducerSelectorBlock.payload))+
    (2*u.length+3)+(9*(encodeRecords (labelRows b)).length+8)+(7*(axis+1)+5)+2+
    (4+RecordPrograms.budget (ProducerCoordinateColumn.rowCost axis) (labelRows b)+
      (11*((labelCoords b axis).map List.length).sum+19*(labelRows b).length+6))+
    (2*(axis+1)+3)+
    (26*((labelCoords b axis).map List.length).sum+40*(binaryNat color).length+80)+
    ProducerCheckRowFrame.allowance (ProducerLocalCheckSpec.row b u axis color)+1+1

/-- The exact row service obligation, on the actual fixed command above.
No post-filtered archive is a premise; the source contains raw slots. -/
def RowContract (axis color : Nat) : Prop :=
  ∀ b u rs acc d, Admitted axis b u → Ready axis color ((b,u)::rs) acc d →
    ∃ t e, t ≤ rowCost axis color b u ∧ Eval rowCommand t d e ∧
      Ready axis color rs ((ProducerLocalCheckSpec.row b u axis color).fields++acc) e

def scanCost (axis color : Nat) (rs : List (List Slot × Mask)) : Nat :=
  (rs.map fun (b,u) => rowCost axis color b u+1).sum+1

/-- Measured outer loop, without any assumed traversal or filtering.
The remaining row contract is solely the straight-line composition of
the field loader, block scan, coordinate extraction, flags and framing. -/
theorem loop_eval (axis color : Nat) (contract : RowContract axis color)
    (rs : List (List Slot × Mask)) (acc : List (List Bool)) (d : Data)
    (valid : ∀ bu ∈ rs, Admitted axis bu.1 bu.2) (h : Ready axis color rs acc d) :
    ∃ t e, t ≤ scanCost axis color rs ∧ Eval loop t d e ∧
      Ready axis color [] ((rs.map fun (b,u) => ProducerLocalCheckSpec.row b u axis color).reverse.flatMap
        ProducerLocalCheckSpec.CheckRow.fields++acc) e := by
  induction rs generalizing d acc with
  | nil =>
    have hg : d.regs 18 = false := by simpa using h.guard
    exact ⟨1,d,by simp [scanCost],.while_false hg,by simpa using h⟩
  | cons bu rs ih =>
    obtain ⟨b,u⟩ := bu
    have hb := valid (b,u) (by simp)
    obtain ⟨t,m,ht,hm,hr⟩ := contract b u rs acc d hb h
    obtain ⟨v,e,hv,he,hout⟩ := ih _ m (fun bu hbu => valid bu (by simp [hbu])) hr
    have hg : d.regs 18 = true := by simpa using h.guard
    refine ⟨t+v+1,e,?_,.while_true hg hm he,?_⟩
    · simp only [scanCost,List.map_cons,List.sum_cons] at hv ⊢
      omega
    · simpa only [List.map_cons,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.append_assoc] using hout

/-- Output is exactly the archive required by the fixed physical guard.
This is a theorem about the measured loop, not an independently
generated Boolean selector table. -/
theorem prepared_loop_eval (p : Prepared) (axis color : Nat)
    (contract : RowContract axis color) (d : Data)
    (valid : ∀ bu ∈ inputs p, Admitted axis bu.1 bu.2)
    (h : Ready axis color (inputs p) [] d) :
    ∃ t e, t ≤ scanCost axis color (inputs p) ∧ Eval loop t d e ∧
      e.stacks 14 = ProducerLocalCheckSpec.archive p axis color ∧
      e.stacks 9 = radixWord axis ∧ e.stacks 12 = (binaryNat color).reverse := by
  obtain ⟨t,e,ht,he,hr⟩ := loop_eval axis color contract (inputs p) [] d valid h
  refine ⟨t,e,ht,he,?_,hr.axisWord,hr.colorWord⟩
  simpa [inputRows,ProducerLocalCheckSpec.archive,List.append_nil] using
    (hr.archive.trans (congrArg encodeRecords (by
      change (inputRows p axis color).reverse.flatMap ProducerLocalCheckSpec.CheckRow.fields++[] = _
      rw [inputRows_eq,List.append_nil])))

#print axioms inputRows_eq
#print axioms label_pick
#print axioms loop_eval
#print axioms prepared_loop_eval
end GIR.Complexity.ProducerSelectorArchive
