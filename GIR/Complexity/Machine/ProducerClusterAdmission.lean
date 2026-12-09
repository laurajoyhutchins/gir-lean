import GIR.Complexity.Machine.ProducerCoordinateColumn
import GIR.Complexity.Machine.ProducerDigitQuery

/-! End-to-end physical cluster admission from the nested address archive
and copied live unary axis/color digits. The fixed layout is a relocatable
service; the caller must charge copying the reusable archives. No local
width, membership mask, or binary color word is supplied at entry. -/
namespace GIR.Complexity.ProducerClusterAdmission
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.Geography GIR.Counting ProducerControl

abbrev Data := State 12 16
abbrev Code := Cmd 12 16
def columnRegs : Fin 8 → Fin 12 := Fin.castAdd 4
def columnStacks : Fin 8 → Fin 16 := Fin.castAdd 8
def digitRegs : Fin 3 → Fin 12 := Fin.castAdd 9
def digitStacks : Fin 3 → Fin 16 := ![8,9,12]
def widthRegs : Fin 7 → Fin 12 := Fin.castAdd 5
def widthStacks : Fin 7 → Fin 16 := ![0,1,8,3,4,10,11]

theorem columnRegs_inj : Function.Injective columnRegs := Fin.castAdd_injective 8 4
theorem columnStacks_inj : Function.Injective columnStacks := Fin.castAdd_injective 8 8
theorem digitRegs_inj : Function.Injective digitRegs := Fin.castAdd_injective 3 9
theorem digitStacks_inj : Function.Injective digitStacks := by decide
theorem widthRegs_inj : Function.Injective widthRegs := Fin.castAdd_injective 7 5
theorem widthStacks_inj : Function.Injective widthStacks := by decide

def assignment : Ports 12 16 := ⟨8,9,10,11,13,14,15⟩
theorem assignment_valid : Valid assignment := by constructor <;> decide

def extractColumn : Code := liftCommand ProducerCoordinateColumn.command 0 0 columnRegs columnStacks
def convertColor : Code := liftCommand ProducerDigitQuery.command 0 0 digitRegs digitStacks
def computeWidth : Code := liftCommand ProducerClusterWidth.command 0 6 widthRegs widthStacks
def reseed : Code := reloadAssignments assignment 11 12

def command : Code := .seq extractColumn (.seq convertColor (.seq computeWidth reseed))

def width (p : Prepared) (axis color : Nat) : Nat :=
  GIR.Complexity.clusterVariableCount (preparedView p) axis color

def membership (p : Prepared) (axis color : Nat) : List Bool :=
  (p.placement.variables.map fun addr => addr[axis]! == color).reverse

def columnCost (p : Prepared) (axis : Nat) : Nat :=
  4+RecordPrograms.budget (ProducerCoordinateColumn.rowCost axis) (ProducerCoordinateColumn.preparedRows p)+
  (11*((ProducerClusterWidth.coordinateRecords p axis).map List.length).sum+
    19*(ProducerCoordinateColumn.preparedRows p).length+6)

def digitCost (color : Nat) : Nat := 8*color*color+40*color+61
def widthCost (p : Prepared) (axis color : Nat) : Nat :=
  4+RecordPrograms.budget (fun bits => 20*(bits.length+(binaryNat color).length+1)+5)
    (ProducerClusterWidth.coordinateRecords p axis)
def allowance (p : Prepared) (axis color old : Nat) : Nat :=
  columnCost p axis+digitCost color+widthCost p axis color+4*old+14*width p axis color+19

structure Ready (p : Prepared) (axis color old : Nat) (d : Data) : Prop where
  rows : d.stacks 0 = encodeRecords (ProducerCoordinateColumn.preparedRows p)
  payload : d.stacks 1 = []
  axis : d.stacks 2 = radixWord axis
  row : d.stacks 3 = []
  selected : d.stacks 4 = []
  counter : d.stacks 5 = []
  scratch : d.stacks 6 = []
  output : d.stacks 7 = encodeRecords []
  color : d.stacks 8 = radixWord color
  digitScratch : d.stacks 9 = []
  mask : d.stacks 10 = []
  width : d.stacks 11 = []
  tmp : d.stacks 12 = []
  remaining : d.stacks 13 = List.replicate old true
  budget : d.stacks 14 = List.replicate old true
  path : d.stacks 15 = []

/-- Exact linkage of the row-major archive, digit conversion, membership
comparison and assignment reseeding. Only the actual copied source words
and the old assignment counter are assumed. -/
theorem command_eval (p : Prepared) (axis color old : Nat) (d : Data)
    (hadmit : ∀ a ∈ p.placement.variables, axis < a.length)
    (h : Ready p axis color old d) :
    ∃ t next, t ≤ allowance p axis color old ∧ Eval command t d next ∧
      next.stacks 10 = membership p axis color ∧
      next.stacks 11 = List.replicate (width p axis color) true ∧
      MaskReady assignment (fun (_ : Unit) _ => True) (width p axis color) (width p axis color) () next ∧
      next.stacks 2 = radixWord axis ∧ next.stacks 8 = (binaryNat color).reverse ∧
      next.stacks 12 = [] := by
  let cv := projectState columnRegs columnStacks d
  have ci : ProducerCoordinateColumn.Invariant axis cv :=
    ⟨h.axis,h.row,h.selected,h.counter,h.scratch⟩
  obtain ⟨u,ce,hu,he,c0,c1,cI,c7⟩ :=
    ProducerCoordinateColumn.prepared_command_eval p axis cv hadmit h.rows h.payload ci h.output
  let a := embedState columnRegs columnStacks d ce
  have hcol := eval_liftCommand_from_state ProducerCoordinateColumn.command 0 0 columnRegs columnStacks d
    columnRegs_inj columnStacks_inj he
  have af (i : Fin 16) (hi : ∀ j, columnStacks j ≠ i) : a.stacks i = d.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  have ai (i : Fin 8) : a.stacks (columnStacks i) = ce.stacks i :=
    embedState_stack columnRegs columnStacks d ce columnStacks_inj i
  have a8 : a.stacks 8 = radixWord color := (af 8 (by decide)).trans h.color
  have a9 : a.stacks 9 = [] := (af 9 (by decide)).trans h.digitScratch
  have a12 : a.stacks 12 = [] := (af 12 (by decide)).trans h.tmp
  let regs : Fin 3 → Bool := a.regs ∘ digitRegs
  have dp : projectState digitRegs digitStacks a = CanonicalWordProgram.state regs (radixWord color) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i <;> first | exact a8 | exact a9 | exact a12
  obtain ⟨v,hv,hde⟩ := ProducerDigitQuery.command_eval color regs
  rw [← dp] at hde
  let de := CanonicalWordProgram.state CanonicalWordProgram.zeroRegs (binaryNat color).reverse []
  let b := embedState digitRegs digitStacks a de
  have hdigit := eval_liftCommand_from_state ProducerDigitQuery.command 0 0 digitRegs digitStacks a
    digitRegs_inj digitStacks_inj hde
  have bf (i : Fin 16) (hi : ∀ j, digitStacks j ≠ i) : b.stacks i = a.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  have b8 : b.stacks 8 = (binaryNat color).reverse :=
    embedState_stack digitRegs digitStacks a de digitStacks_inj 0
  have b12 : b.stacks 12 = [] :=
    embedState_stack digitRegs digitStacks a de digitStacks_inj 2
  let wv := projectState widthRegs widthStacks b
  have wi : ProducerClusterWidth.Invariant (binaryNat color) wv :=
    ⟨b8,(bf 3 (by decide)).trans ((ai 3).trans cI.2.1),
      (bf 4 (by decide)).trans ((ai 4).trans cI.2.2.1)⟩
  have w0 : wv.stacks 0 = encodeRecords (ProducerClusterWidth.coordinateRecords p axis) :=
    (bf 0 (by decide)).trans ((ai 0).trans c0)
  have w1 : wv.stacks 1 = [] := (bf 1 (by decide)).trans ((ai 1).trans c1)
  have wm : wv.stacks 5 = [] := (bf 10 (by decide)).trans ((af 10 (by decide)).trans h.mask)
  have ww : wv.stacks 6 = [] := (bf 11 (by decide)).trans ((af 11 (by decide)).trans h.width)
  obtain ⟨w,we,hw,hwe,w0',w1',wI,wM,wW⟩ :=
    ProducerClusterWidth.prepared_command_eval p axis color wv w0 w1 wi wm ww
  let c := embedState widthRegs widthStacks b we
  have hwidth := eval_liftCommand_from_state ProducerClusterWidth.command 0 6 widthRegs widthStacks b
    widthRegs_inj widthStacks_inj hwe
  have cf (i : Fin 16) (hi : ∀ j, widthStacks j ≠ i) : c.stacks i = b.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  have c10 : c.stacks 10 = membership p axis color :=
    (embedState_stack widthRegs widthStacks b we widthStacks_inj 5).trans wM
  have c11 : c.stacks 11 = List.replicate (width p axis color) true :=
    (embedState_stack widthRegs widthStacks b we widthStacks_inj 6).trans wW
  have c8 : c.stacks 8 = (binaryNat color).reverse :=
    (embedState_stack widthRegs widthStacks b we widthStacks_inj 2).trans wI.1
  have c2 : c.stacks 2 = radixWord axis :=
    (cf 2 (by decide)).trans ((bf 2 (by decide)).trans ((ai 2).trans cI.1))
  have c12 : c.stacks 12 = [] := (cf 12 (by decide)).trans b12
  have c13 : c.stacks 13 = List.replicate old true :=
    (cf 13 (by decide)).trans ((bf 13 (by decide)).trans ((af 13 (by decide)).trans h.remaining))
  have c14 : c.stacks 14 = List.replicate old true :=
    (cf 14 (by decide)).trans ((bf 14 (by decide)).trans ((af 14 (by decide)).trans h.budget))
  have c15 : c.stacks 15 = [] :=
    (cf 15 (by decide)).trans ((bf 15 (by decide)).trans ((af 15 (by decide)).trans h.path))
  obtain ⟨next,hr,hready,hsrc,htmp,hout⟩ := reloadAssignments_eval assignment assignment_valid 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    old (width p axis color) (fun (_ : Unit) _ => True) (fun _ _ _ _ _ => True.intro) () c
    c11 c13 c14 c15 c12 trivial
  have htrace := hcol.seq (hdigit.seq (hwidth.seq hr))
  refine ⟨_,next,?_,htrace,?_,hsrc,hready,?_,?_,htmp⟩
  · unfold allowance columnCost digitCost widthCost
    omega
  · exact (hout.2 10 (by decide) (by decide) (by decide)).trans c10
  · exact (hout.2 2 (by decide) (by decide) (by decide)).trans c2
  · exact (hout.2 8 (by decide) (by decide) (by decide)).trans c8

/-- Coordinate-existence follows from the actual finite placement
admission predicate, rather than being an additional computational gate. -/
theorem axis_exists_of_placementOK (p : Prepared) (n axis : Nat) (rows : List (List Nat))
    (h : placementOK n rows p.placement = true) (ha : axis < 2*p.placement.k) :
    ∀ a ∈ p.placement.variables, axis < a.length := by
  have h' := h
  simp only [placementOK,Bool.and_eq_true_iff] at h'
  have haddr : (p.placement.variables++p.placement.predicates).all
      (fun a => a.length == 2*p.placement.k && a.all (· < p.placement.g)) = true := by
    tauto
  intro a hm
  have hh := List.all_eq_true.mp haddr a (List.mem_append_left _ hm)
  have hl := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh).1
  omega

#print axioms command_eval
#print axioms axis_exists_of_placementOK
end GIR.Complexity.ProducerClusterAdmission
