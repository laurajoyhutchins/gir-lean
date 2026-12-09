import GIR.Complexity.Machine.ProducerControllerAdmission
import GIR.Complexity.Representation.BatchRecordModel
import OAI.Algorithms.SubexponentialSAT.ExecCNFMembership
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Scan the actual coordinate records of one axis in variable-ID order.
The existing verified word equality is the comparison, not a semantic
test. Every coordinate is visited, including nonmembers. The result
contains both the reverse membership mask and the unary local width.
Loading the selected-axis coordinate column and the encoded color is a
separate, explicitly charged input-preparation obligation. -/
namespace GIR.Complexity.ProducerClusterWidth
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding GIR.Geography GIR.Counting
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

abbrev Data := State 7 7
abbrev Code := Cmd 7 7

def ports : RecordPrograms.Ports 7 7 where
  tag := 5
  present := 6
  found := 4
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def eqStacks : Fin 5 → Fin 7 := Fin.castAdd 2
theorem eqStacks_inj : Function.Injective eqStacks := Fin.castAdd_injective 5 2

def compare : Code := liftCommand ExecCNFMembership.callback 1 4 id eqStacks

def atom (a : StructuredProgram.Atom 7 7) : Code := .base (.atom a)

/-- Emit membership and, on a match, one true mark on the width stack.
Reset the found flag so the existing record iterator never exits early. -/
def recordMatch : Code :=
  .seq (atom (.push 5 4))
    (.seq (.ite 4 (atom (.push 6 4)) (.base .skip))
      (atom (.set 4 false)))

def callback : Code := .seq compare recordMatch
def command : Code := RecordPrograms.iterate ports callback

def Invariant (query : List Bool) (d : Data) : Prop :=
  d.stacks 2 = query.reverse ∧ d.stacks 3 = [] ∧ d.stacks 4 = []

def Effect (query bits : List Bool) (a b : Data) : Prop :=
  b.stacks 5 = decide (bits = query) :: a.stacks 5 ∧
  b.stacks 6 = (if bits = query then true :: a.stacks 6 else a.stacks 6)

private theorem eqFrame (d : Data) (e : ExecCNFMembership.Data) (i : Fin 7)
    (hi : 5 ≤ i.val) : (embedState id eqStacks d e).stacks i = d.stacks i := by
  apply embedState_stack_frame
  rintro ⟨j,hj⟩
  have h : (eqStacks j).val < 5 := j.isLt
  rw [hj] at h
  omega

/-- Exact physical output of the comparison and both output writes. -/
theorem callback_contract (query : List Bool) :
    RecordPrograms.CallbackContractWith ports callback (fun _ => false)
      (fun bits => 20*(bits.length+query.length+1)+5)
      (Invariant query) (Effect query) := by
  intro bits tail base h
  let d := RecordPrograms.state ports base false true false tail bits.reverse
  let view := projectState id eqStacks d
  have h2 : view.stacks 2 = query.reverse := by
    change d.stacks 2 = _
    exact (RecordPrograms.state_stack_frame ports base false true false tail bits.reverse 2 (by decide) (by decide)).trans h.1
  have h3 : view.stacks 3 = [] := by
    change d.stacks 3 = _
    exact (RecordPrograms.state_stack_frame ports base false true false tail bits.reverse 3 (by decide) (by decide)).trans h.2.1
  have h4 : view.stacks 4 = [] := by
    change d.stacks 4 = _
    exact (RecordPrograms.state_stack_frame ports base false true false tail bits.reverse 4 (by decide) (by decide)).trans h.2.2
  obtain ⟨t,ht,e,he,heq,e0,e1,e2,e3,e4,e5,e6⟩ :=
    ExecCNFMembership.callback_eval view h3 h4
  have h1 : view.stacks 1 = bits.reverse := RecordPrograms.state_payload ports base false true false tail bits.reverse
  have h0 : view.stacks 0 = tail := RecordPrograms.state_source ports base false true false tail bits.reverse
  simp only [h1,h2,List.length_reverse] at ht
  let mid := embedState id eqStacks d e
  have hm : Eval compare (t+1) d mid :=
    eval_liftCommand_from_state ExecCNFMembership.callback 1 4 id eqStacks d
      Function.injective_id eqStacks_inj he
  have hmatch : mid.regs 4 = decide (bits = query) := by
    have hreg : mid.regs 4 = e.regs 4 := embedState_register id eqStacks d e Function.injective_id 4
    rw [hreg,heq,h1,h2]
    simp
  have hm0 : mid.stacks 0 = tail := (embedState_stack id eqStacks d e eqStacks_inj 0).trans (e0.trans h0)
  have hm1 : mid.stacks 1 = [] := (embedState_stack id eqStacks d e eqStacks_inj 1).trans e1
  have hm2 : mid.stacks 2 = query.reverse := (embedState_stack id eqStacks d e eqStacks_inj 2).trans (e2.trans h2)
  have hm3 : mid.stacks 3 = [] := (embedState_stack id eqStacks d e eqStacks_inj 3).trans e3
  have hm4 : mid.stacks 4 = [] := (embedState_stack id eqStacks d e eqStacks_inj 4).trans e4
  have hm5 : mid.stacks 5 = base.stacks 5 :=
    (eqFrame d e 5 (by decide)).trans (RecordPrograms.state_stack_frame ports base false true false tail bits.reverse 5 (by decide) (by decide))
  have hm6 : mid.stacks 6 = base.stacks 6 :=
    (eqFrame d e 6 (by decide)).trans (RecordPrograms.state_stack_frame ports base false true false tail bits.reverse 6 (by decide) (by decide))
  have htag : mid.regs 5 = false := (embedState_register id eqStacks d e Function.injective_id 5).trans
    (e5.trans (RecordPrograms.state_tag ports base false true false tail bits.reverse))
  have hpresent : mid.regs 6 = true := (embedState_register id eqStacks d e Function.injective_id 6).trans
    (e6.trans (RecordPrograms.state_present ports base false true false tail bits.reverse))
  let a := (StructuredProgram.Atom.push 5 4).eval mid
  have ha : Eval (atom (.push 5 4)) 1 mid a := .base (.atom _ _)
  by_cases hq : bits = query
  · have hreg : a.regs 4 = true := by
      simpa [a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,hq] using hmatch
    let b := (StructuredProgram.Atom.push 6 4).eval a
    let next := (StructuredProgram.Atom.set 4 false).eval b
    have hb : Eval (.ite 4 (atom (.push 6 4)) (.base .skip)) 2 a b :=
      .ite_true hreg (.base (.atom _ _))
    have hc : Eval (atom (.set 4 false)) 1 b next := .base (.atom _ _)
    have hs : RecordPrograms.state ports next false true false tail [] = next := by
      apply RecordPrograms.state_eq_self <;>
        simp [ports,next,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg,execInstr,hm0,hm1,htag,hpresent]
    refine ⟨t+1+(1+(2+1)),next,by dsimp only; omega,?_,?_,?_⟩
    · simp [Invariant,next,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,hm2,hm3,hm4]
    · simp [Effect,next,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,hm5,hm6,hmatch,hq]
    · rw [hs]; exact hm.seq (ha.seq (hb.seq hc))
  · have hreg : a.regs 4 = false := by
      simpa [a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,hq] using hmatch
    let next := (StructuredProgram.Atom.set 4 false).eval a
    have hb : Eval (.ite 4 (atom (.push 6 4)) (.base .skip)) 1 a a :=
      .ite_false hreg (.base (.skip _))
    have hc : Eval (atom (.set 4 false)) 1 a next := .base (.atom _ _)
    have hs : RecordPrograms.state ports next false true false tail [] = next := by
      apply RecordPrograms.state_eq_self <;>
        simp [ports,next,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg,execInstr,hm0,hm1,htag,hpresent]
    refine ⟨t+1+(1+(1+1)),next,by dsimp only; omega,?_,?_,?_⟩
    · simp [Invariant,next,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,hm2,hm3,hm4]
    · simp [Effect,next,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,hm5,hm6,hmatch,hq]
    · rw [hs]; exact hm.seq (ha.seq (hb.seq hc))

private theorem membershipFold (query : List Bool) (records : List (List Bool)) (acc : List Bool) :
    records.foldl (fun a bits => decide (bits = query)::a) acc =
      (records.map (fun bits => decide (bits = query))).reverse ++ acc := by
  induction records generalizing acc with
  | nil => rfl
  | cons b bs ih => simp [ih,List.reverse_cons,List.append_assoc]

private theorem widthFold (query : List Bool) (records : List (List Bool)) (acc : List Bool) :
    records.foldl (fun a bits => if bits = query then true::a else a) acc =
      List.replicate (records.countP (fun bits => decide (bits = query))) true ++ acc := by
  induction records generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b = query
    · simp [ih,h]
      rw [List.replicate_succ',List.append_assoc]
      rfl
    · simp [ih,h]

/-- Physical full scan, producing the mask in reverse order, the exact
unary count, and retaining the runtime color query. -/
theorem command_eval (query : List Bool) (records : List (List Bool)) (suffix : List Bool)
    (d : Data) (hs : d.stacks 0 = encodeRecords records ++ suffix)
    (hp : d.stacks 1 = []) (hq : Invariant query d) :
    ∃ t next, t ≤ 3+RecordPrograms.budget
        (fun bits => 20*(bits.length+query.length+1)+5) records ∧
      Eval command t d next ∧ next.stacks 0 = suffix ∧ next.stacks 1 = [] ∧
      Invariant query next ∧
      next.stacks 5 = (records.map (fun bits => decide (bits = query))).reverse ++ d.stacks 5 ∧
      next.stacks 6 = List.replicate (records.countP (fun bits => decide (bits = query))) true ++ d.stacks 6 := by
  have hs' : d.stacks 0 = Encoding.encodeList id records ++ suffix := hs
  obtain ⟨t,base,ht,hbase,hvis,he⟩ :=
    RecordPrograms.iterate_run_with ports callback (fun _ => false)
      (fun bits => 20*(bits.length+query.length+1)+5) (Invariant query) (Effect query)
      (callback_contract query) records suffix d hq (d.regs 5) (d.regs 6) (d.regs 4)
  have hi := RecordPrograms.state_eq_self ports d (d.regs 5) (d.regs 6) (d.regs 4)
    (Encoding.encodeList id records ++ suffix) [] rfl rfl rfl hs' hp
  rw [hi] at he
  have hu' (rs : List (List Bool)) : RecordPrograms.unread (fun _ => false) rs suffix = suffix := by
    induction rs with
    | nil => rfl
    | cons b bs ih => simpa [RecordPrograms.unread] using ih
  have hu := hu' records
  have hm := hvis.fold_of_false (fun _ _ => rfl) (fun a => a.stacks 5)
    (fun a bits => decide (bits = query)::a) (fun _ _ _ h => h.1)
  have hw := hvis.fold_of_false (fun _ _ => rfl) (fun a => a.stacks 6)
    (fun a bits => if bits = query then true::a else a) (fun _ _ _ h => h.2)
  let next := RecordPrograms.state ports base false true
    (records.any fun _ => false) (RecordPrograms.unread (fun _ => false) records suffix) []
  refine ⟨t,next,ht,he,?_,?_,?_,?_,?_⟩
  · change (RecordPrograms.state ports base false true _ _ []).stacks ports.source = suffix
    rw [RecordPrograms.state_source,hu]
  · exact RecordPrograms.state_payload ports base _ _ _ _ _
  · rcases hbase with ⟨a,b,c⟩
    exact ⟨(RecordPrograms.state_stack_frame ports base _ _ _ _ _ 2 (by decide) (by decide)).trans a,
      (RecordPrograms.state_stack_frame ports base _ _ _ _ _ 3 (by decide) (by decide)).trans b,
      (RecordPrograms.state_stack_frame ports base _ _ _ _ _ 4 (by decide) (by decide)).trans c⟩
  · rw [membershipFold] at hm
    exact (RecordPrograms.state_stack_frame ports base _ _ _ _ _ 5 (by decide) (by decide)).trans hm
  · rw [widthFold] at hw
    exact (RecordPrograms.state_stack_frame ports base _ _ _ _ _ 6 (by decide) (by decide)).trans hw

/-- The selected-axis archive contains coordinates, not membership bits
or a precomputed cluster width. -/
def coordinateRecords (p : GIR.Geography.Prepared) (axis : Nat) : List (List Bool) :=
  p.placement.variables.map (fun address => binaryNat address[axis]!)

theorem binary_eq (a b : Nat) : binaryNat a = binaryNat b ↔ a = b := by
  constructor
  · intro h
    have hv := congrArg BinaryArithmetic.toNat h
    simpa only [BatchRecordModel.binaryNat_toNat] using hv
  · intro h; rw [h]

theorem coordinateCount_eq (p : GIR.Geography.Prepared) (axis color : Nat) :
    (coordinateRecords p axis).countP (fun bits => decide (bits = binaryNat color)) =
      GIR.Complexity.clusterVariableCount (preparedView p) axis color := by
  rw [GIR.Complexity.clusterVariableCount_eq_countP]
  unfold coordinateRecords
  rw [List.countP_map]
  congr 1
  funext addr
  simp [Function.comp_def,binary_eq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem prepared_command_eval (p : GIR.Geography.Prepared) (axis color : Nat) (d : Data)
    (hs : d.stacks 0 = encodeRecords (coordinateRecords p axis))
    (hp : d.stacks 1 = []) (hq : Invariant (binaryNat color) d)
    (hm : d.stacks 5 = []) (hw : d.stacks 6 = []) :
    ∃ t next, t ≤ 3+RecordPrograms.budget
      (fun bits => 20*(bits.length+(binaryNat color).length+1)+5) (coordinateRecords p axis) ∧
      Eval command t d next ∧ next.stacks 0 = [] ∧ next.stacks 1 = [] ∧
      Invariant (binaryNat color) next ∧
      next.stacks 5 = ((p.placement.variables.map fun addr => addr[axis]! == color)).reverse ∧
      next.stacks 6 = List.replicate (GIR.Complexity.clusterVariableCount (preparedView p) axis color) true := by
  obtain ⟨t,next,ht,he,h0,h1,hi,hmask,hwidth⟩ :=
    command_eval (binaryNat color) (coordinateRecords p axis) [] d
      (by simpa using hs) hp hq
  rw [coordinateCount_eq,hw,List.append_nil] at hwidth
  refine ⟨t,next,ht,he,by simpa using h0,h1,hi,?_,hwidth⟩
  rw [hmask,hm,List.append_nil]
  simp [coordinateRecords,List.map_map,Function.comp_def,binary_eq]
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp

#print axioms callback_contract
#print axioms command_eval
#print axioms coordinateCount_eq
#print axioms prepared_command_eval
end GIR.Complexity.ProducerClusterWidth
