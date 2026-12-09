import GIR.Complexity.Machine.ProducerAssignmentGuardExecution
import GIR.Complexity.Machine.ProducerSelectorReplay
import GIR.Complexity.Machine.ProducerClusterReplay
import GIR.Complexity.Machine.ProducerInputLoad
import GIR.Complexity.Machine.ProducerProductUnit
import GIR.Complexity.Machine.ProducerRowReset
import GIR.Complexity.Machine.ProducerLayoutAudit
import GIR.Complexity.Machine.PhysicalRetrievalFactor
import GIR.Complexity.Machine.ScheduledClusterStep
import GIR.Complexity.Machine.ScheduledFactorFold
import GIR.Complexity.Machine.ProducerControlBridge
import GIR.Complexity.Machine.FactorArchiveAppend
import GIR.Complexity.Machine.ProducerAxisBatchLink
import GIR.Complexity.Machine.ProducerFieldLoader
import GIR.Complexity.Mathematical.PhysicalServiceArithmetic

/-! Single static producer control graph. The existing physical retrieval,
inner factor fold, signed cluster update, outer factor fold, archive writers,
axis conversion and batch writer are linked by fixed physical ports.

Services are fixed commands, not semantic callbacks. Their implementation and
ordered-prefix Eval contracts are the remaining construction obligations.
This file is a composition boundary, not an assertion that arbitrary services
compute GIR, nor an end-to-end complexity theorem. -/
namespace GIR.Complexity.PhysicalProducerComposition
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open ProducerControl (Ports)
open SubexpNormalizeProgram (filterState)
open ContractionBatch (Batch)

abbrev Data := State 280 224
abbrev Code := Cmd 280 224

def outerRegs : Fin 74 → Fin 280 := Fin.castAdd 206
def outerStacks : Fin 60 → Fin 224 := Fin.castAdd 164
def clusterRegs (i : Fin 145) : Fin 280 := ⟨74+i.val,by omega⟩
def clusterStacks (i : Fin 109) : Fin 224 := ⟨60+i.val,by omega⟩
def retrievalRegs (i : Fin 21) : Fin 280 := ⟨219+i.val,by omega⟩
def retrievalStacks (i : Fin 26) : Fin 224 := ⟨169+i.val,by omega⟩
def frameRegs : Fin 3 → Fin 280 := ![274,275,276]
def innerAppendStacks : Fin 4 → Fin 224 := ![193,220,219,221]
def outerAppendStacks : Fin 4 → Fin 224 := ![60,220,218,221]
def innerRestoreStacks : Fin 4 → Fin 224 := ![219,220,167,221]
def outerRestoreStacks : Fin 4 → Fin 224 := ![218,220,52,221]
def finalStacks : Fin 57 → Fin 224 := Fin.castAdd 167

theorem outerRegs_inj : Function.Injective outerRegs := Fin.castAdd_injective 74 206
theorem outerStacks_inj : Function.Injective outerStacks := Fin.castAdd_injective 60 164
theorem clusterRegs_inj : Function.Injective clusterRegs := by
  intro i j h; apply Fin.ext
  have hh := congrArg Fin.val h
  change 74+i.val = 74+j.val at hh
  omega
theorem clusterStacks_inj : Function.Injective clusterStacks := by
  intro i j h; apply Fin.ext
  have hh := congrArg Fin.val h
  change 60+i.val = 60+j.val at hh
  omega
theorem retrievalRegs_inj : Function.Injective retrievalRegs := by
  intro i j h; apply Fin.ext
  have hh := congrArg Fin.val h
  change 219+i.val = 219+j.val at hh
  omega
theorem retrievalStacks_inj : Function.Injective retrievalStacks := by
  intro i j h; apply Fin.ext
  have hh := congrArg Fin.val h
  change 169+i.val = 169+j.val at hh
  omega
theorem frameRegs_inj : Function.Injective frameRegs := by decide
theorem innerAppendStacks_inj : Function.Injective innerAppendStacks := by decide
theorem outerAppendStacks_inj : Function.Injective outerAppendStacks := by decide
theorem innerRestoreStacks_inj : Function.Injective innerRestoreStacks := by decide
theorem outerRestoreStacks_inj : Function.Injective outerRestoreStacks := by decide
theorem finalStacks_inj : Function.Injective finalStacks := Fin.castAdd_injective 57 167

def eta : Ports 280 224 := ⟨240,241,242,243,195,196,197⟩
def axis : Ports 280 224 := ⟨244,245,246,247,198,199,57⟩
def gamma : Ports 280 224 := ⟨248,249,250,251,200,201,202⟩
def mask : Ports 280 224 := ⟨252,253,254,255,203,204,205⟩
def color : Ports 280 224 := ⟨256,257,258,259,206,207,208⟩
def assignment : Ports 280 224 := ⟨260,261,262,263,209,210,211⟩
def factor : Ports 280 224 := ⟨264,265,266,267,212,213,214⟩
def candidate : Ports 280 224 := ⟨268,269,270,271,215,216,217⟩

/-- Runtime service flags. They are set by physical code, never by a host
decision on mathematical advice or assignments. -/
def accepted : Fin 280 := 272
def retrievalKind : Fin 280 := 273

def atom (a : StructuredProgram.Atom 280 224) : Code := .base (.atom a)

def initializeArchive (dst : Fin 224) : Code :=
  .seq (atom (.set 274 false)) (atom (.push dst 274))

/-- Seed the actual empty archive with its one-bit terminator.
An occupied archive is not silently discarded. -/
theorem initializeArchive_eval (dst : Fin 224) (d : Data)
    (hempty : d.stacks dst = []) :
    ∃ e, Eval (initializeArchive dst) 2 d e ∧
      e.stacks dst = encodeRecords [] ∧
      (∀ i : Fin 224, i ≠ dst → e.stacks i = d.stacks i) ∧
      e.regs 274 = false ∧
      (∀ i : Fin 280, i ≠ 274 → e.regs i = d.regs i) := by
  let a := (StructuredProgram.Atom.set (s:=224) (274 : Fin 280) false).eval d
  let e := (StructuredProgram.Atom.push dst (274 : Fin 280)).eval a
  refine ⟨e,.seq (.base (.atom _ _)) (.base (.atom _ _)),?_,?_,?_,?_⟩
  · simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hempty,Encoding.encodeList]
  · intro i hi
    simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hi]
  · simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr]
  · intro i hi
    simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hi]

#print axioms initializeArchive_eval

def retrievalTerm : Code :=
  liftCommand PhysicalRetrievalFactor.command 0 24 retrievalRegs retrievalStacks

def clusterStep : Code :=
  liftCommand ScheduledClusterStep.command 107 0 clusterRegs clusterStacks

def appendInner : Code :=
  liftCommand FactorArchiveAppend.command 0 2 frameRegs innerAppendStacks

def appendOuter : Code :=
  liftCommand FactorArchiveAppend.command 0 2 frameRegs outerAppendStacks

def restoreInner : Code :=
  liftCommand ProducerBatchLink.finishLocal 0 2 frameRegs innerRestoreStacks

def restoreOuter : Code :=
  liftCommand ProducerBatchLink.finishLocal 0 2 frameRegs outerRestoreStacks

def appendBatch : Code :=
  liftCommand (ProducerAxisBatchLink.command FactorListFold.command)
    52 53 outerRegs outerStacks

def finishStream : Code :=
  liftCommand ProducerBatchLink.finish 53 56 outerRegs finalStacks

/-- These three views are the actual row allocations of the already linked
arithmetic commands. The source/factor archives at 52 and 167 and the
cluster width archive at 112 are not reset by a row reset. -/
def rowRegisters (offset : Nat) (h : offset+68 ≤ 280) (i : Fin 68) : Fin 280 :=
  ⟨offset+i.val,by have := i.isLt; omega⟩
def rowStacks (offset : Nat) (h : offset+52 ≤ 224) (i : Fin 52) : Fin 224 :=
  ⟨offset+i.val,by have := i.isLt; omega⟩
theorem rowRegisters_inj (offset : Nat) (h : offset+68 ≤ 280) :
    Function.Injective (rowRegisters offset h) := by
  intro i j hij
  apply Fin.ext
  have hh := congrArg Fin.val hij
  change offset+i.val = offset+j.val at hh
  omega
theorem rowStacks_inj (offset : Nat) (h : offset+52 ≤ 224) :
    Function.Injective (rowStacks offset h) := by
  intro i j hij
  apply Fin.ext
  have hh := congrArg Fin.val hij
  change offset+i.val = offset+j.val at hh
  omega

def resetAt (ro so : Nat) (hr : ro+68 ≤ 280) (hs : so+52 ≤ 224) : Code :=
  liftCommand ProducerRowReset.command 51 0 (rowRegisters ro hr) (rowStacks so hs)
def resetOuter : Code := resetAt 0 0 (by decide) (by decide)
def resetInner : Code := resetAt 146 115 (by decide) (by decide)
def resetCluster : Code := resetAt 74 60 (by decide) (by decide)

theorem resetAt_eval (ro so : Nat) (hr : ro+68 ≤ 280) (hs : so+52 ≤ 224)
    (d : Data) :
    let rs := rowRegisters ro hr
    let st := rowStacks so hs
    let view := projectState rs st d
    ∃ t e, Eval (resetAt ro so hr hs) t d e ∧
      t ≤ ProducerRowReset.initialCost ProducerRowReset.rowPorts view+9 ∧
      projectState rs st e = ProducerRowReset.resetState view ∧
      MeasuredPolynomialProduct.ready [] (projectState rs st e) [] ∧
      (projectState rs st e).stacks 51 = [] ∧
      (∀ i, (∀ j, st j ≠ i) → e.stacks i = d.stacks i) ∧
      (∀ i, (∀ j, rs j ≠ i) → e.regs i = d.regs i) := by
  dsimp only
  let rs := rowRegisters ro hr
  let st := rowStacks so hs
  let view := projectState rs st d
  obtain ⟨u,hu,h,hready,h51⟩ := ProducerRowReset.command_eval view
  let out := ProducerRowReset.resetState view
  let e := embedState rs st d out
  have he := eval_liftCommand_from_state ProducerRowReset.command 51 0 rs st d
    (rowRegisters_inj ro hr) (rowStacks_inj so hs) h
  have hv : projectState rs st e = out :=
    projectState_embed rs st d out (rowRegisters_inj ro hr) (rowStacks_inj so hs)
  refine ⟨u+1,e,he,by omega,hv,?_,?_,?_,?_⟩
  · rw [hv]; exact hready
  · rw [hv]; exact h51
  · intro i hi
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    exact hi j hj

#print axioms resetAt_eval

/-- Shared width archive 222 belongs to prepared producer input.
223, 220 and 221 are disposable scratch; 277 is the unit sign register.
The only intentional overlap with either arithmetic row is its output
accumulator (0 for outer, 115 for inner). -/
def unitRegs : Fin 4 → Fin 280 := ![274,275,276,277]
def unitStacks (dst : Fin 224) : Fin 5 → Fin 224 := ![222,223,220,221,dst]
def outerUnit : Code := liftCommand ProducerProductUnit.command 0 4 unitRegs (unitStacks 0)
def innerUnit : Code := liftCommand ProducerProductUnit.command 0 4 unitRegs (unitStacks 115)

theorem unitRegs_inj : Function.Injective unitRegs := by decide
theorem outerUnitStacks_inj : Function.Injective (unitStacks 0) := by decide
theorem innerUnitStacks_inj : Function.Injective (unitStacks 115) := by decide

/-- Lift the measured unit generator without altering any surrounding
controller frames, row scratch or other input archive. -/
theorem unit_on_ports (dst : Fin 224) (hdst : Function.Injective (unitStacks dst))
    (W : Nat) (d : Data)
    (hwidth : d.stacks 222 = List.replicate W true)
    (h223 : d.stacks 223 = []) (h220 : d.stacks 220 = [])
    (h221 : d.stacks 221 = []) (hacc : d.stacks dst = encodeRecords []) :
    ∃ t e, Eval (liftCommand ProducerProductUnit.command 0 4 unitRegs (unitStacks dst)) t d e ∧
      t ≤ 49*W+70 ∧
      e.stacks 222 = d.stacks 222 ∧ e.stacks 223 = [] ∧
      e.stacks 220 = [] ∧ e.stacks 221 = [] ∧
      e.stacks dst = encodeRecords ((GIR.Algebra.scalar W 1).map MeasuredPolynomialFold.encodeTerm) ∧
      (∀ i, (∀ j, unitStacks dst j ≠ i) → e.stacks i = d.stacks i) ∧
      (∀ i, (∀ j, unitRegs j ≠ i) → e.regs i = d.regs i) := by
  let u := projectState unitRegs (unitStacks dst) d
  obtain ⟨n,z,hz,hn,h0,h1,h2,h3,h4⟩ :=
    ProducerProductUnit.command_eval W u hwidth h223 h220 h221 hacc
  let e := embedState unitRegs (unitStacks dst) d z
  have he := eval_liftCommand_from_state ProducerProductUnit.command 0 4
    unitRegs (unitStacks dst) d unitRegs_inj hdst hz
  refine ⟨n+1,e,he,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (embedState_stack unitRegs (unitStacks dst) d z hdst 0).trans h0
  · exact (embedState_stack unitRegs (unitStacks dst) d z hdst 1).trans h1
  · exact (embedState_stack unitRegs (unitStacks dst) d z hdst 2).trans h2
  · exact (embedState_stack unitRegs (unitStacks dst) d z hdst 3).trans h3
  · exact (embedState_stack unitRegs (unitStacks dst) d z hdst 4).trans h4
  · intro i hi
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    exact hi j hj

#print axioms unit_on_ports

/-- The signed row's record reader and positive unit-sign control are
initialized by four actual writes. These are the exact local 65, 66,
67 and 71 controls required by ScheduledClusterStep.accepted_eval. -/
def seedSignedControls : Code :=
  .seq (atom (.set 139 false))
    (.seq (atom (.set 140 true))
      (.seq (atom (.set 141 false)) (atom (.set 145 false))))

theorem seedSignedControls_eval (d : Data) :
    ∃ e, Eval seedSignedControls 4 d e ∧
      e.stacks = d.stacks ∧ e.regs 139 = false ∧ e.regs 140 = true ∧
      e.regs 141 = false ∧ e.regs 145 = false ∧
      (∀ i : Fin 280, i ≠ 139 → i ≠ 140 → i ≠ 141 → i ≠ 145 →
        e.regs i = d.regs i) := by
  let a := (StructuredProgram.Atom.set (139 : Fin 280) false).eval d
  let b := (StructuredProgram.Atom.set (140 : Fin 280) true).eval a
  let c := (StructuredProgram.Atom.set (141 : Fin 280) false).eval b
  let e := (StructuredProgram.Atom.set (145 : Fin 280) false).eval c
  have ha : Eval (atom (.set 139 false)) 1 d a := .base (.atom _ _)
  have hb : Eval (atom (.set 140 true)) 1 a b := .base (.atom _ _)
  have hc : Eval (atom (.set 141 false)) 1 b c := .base (.atom _ _)
  have he : Eval (atom (.set 145 false)) 1 c e := .base (.atom _ _)
  refine ⟨e,ha.seq (hb.seq (hc.seq he)),rfl,?_,?_,?_,?_,?_⟩
  all_goals
    first
    | simp [e,c,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr]
    | intro i h1 h2 h3 h4
      simp [e,c,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,h1,h2,h3,h4]

#print axioms seedSignedControls_eval

/-- The prepared row archive is kept in the batch writer's framed work
port 54. Before each cluster, reuse the idle inner row scratch at
115--126. The membership word lives on 58 until the end of the cluster;
the live axis/color paths and assignment controller have exact aliases.
The next resetInner clears all disposable row words before arithmetic. -/
def admissionRegs : Fin 12 → Fin 280 :=
  ![146,147,148,149,150,151,152,153,260,261,262,263]
def admissionStacks : Fin 19 → Fin 224 :=
  ![115,116,117,118,119,120,121,122,123,124,58,125,126,209,210,211,54,57,208]
theorem admissionRegs_inj : Function.Injective admissionRegs := by decide
theorem admissionStacks_inj : Function.Injective admissionStacks := by decide

def clusterAdmission : Code := ProducerClusterReplay.beginCluster admissionRegs admissionStacks

theorem admissionAssignment : ProducerClusterReplay.assignmentAt admissionRegs admissionStacks = assignment := by rfl

/-- No semantic local-width or membership-mask preload. The worker's
actual replay computes these from the preserved prepared rows and live
axis/color digits. The exact old counter width is proof-side only. -/
theorem clusterAdmission_eval (p : GIR.Geography.Prepared) (a c old : Nat) (d : Data)
    (ha : ∀ row ∈ p.placement.variables, a < row.length)
    (h : ProducerClusterReplay.Ready p a c old (projectState admissionRegs admissionStacks d)) :
    ∃ t e, Eval clusterAdmission t d e ∧
      t ≤ ProducerClusterReplay.preparationCost (projectState admissionRegs admissionStacks d)+
        ProducerClusterAdmission.allowance p a c old+2 ∧
      e.stacks 58 = ProducerClusterAdmission.membership p a c ∧
      e.stacks 125 = List.replicate (ProducerClusterAdmission.width p a c) true ∧
      ProducerControl.MaskReady assignment (fun (_ : Unit) _ => True)
        (ProducerClusterAdmission.width p a c) (ProducerClusterAdmission.width p a c) () e ∧
      e.stacks 54 = d.stacks 54 ∧ e.stacks 57 = d.stacks 57 ∧
      e.stacks 208 = d.stacks 208 ∧
      e.stacks 123 = (SqrtLogSpace.DisjointReuse.binaryNat c).reverse ∧
      (∀ i, (∀ j, admissionStacks j ≠ i) → e.stacks i = d.stacks i) ∧
      (∀ i, (∀ j, admissionRegs j ≠ i) → e.regs i = d.regs i) := by
  have he := ProducerClusterReplay.beginCluster_eval admissionRegs admissionStacks
    admissionRegs_inj admissionStacks_inj p a c old d ha h
  rw [admissionAssignment] at he
  exact he

/-- Membership is only live during a cluster. Physically clear it before
the axis-framing service uses this port as scratch. -/
def releaseMembership : Code := .call (StackRoutines.clearProgram 58 274 275)

theorem releaseMembership_eval (d : Data) :
    ∃ e, Eval releaseMembership (2*(d.stacks 58).length+3) d e ∧
      e.stacks 58 = [] ∧
      (∀ i, i ≠ 58 → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 274 → i ≠ 275 → e.regs i = d.regs i) := by
  let e : Data := ⟨readRegs d.regs 274 275 none,StackRoutines.clearStacks 58 d.stacks⟩
  refine ⟨e,.call _ (ListRegisterProgram.clear_run 58 274 275 d.regs d.stacks),?_,?_,?_⟩
  · simp [e,StackRoutines.clearStacks]
  · intro i hi
    exact StackRoutines.clearStacks_frame 58 i d.stacks hi
  · intro i hi hj
    simp [e,readRegs,hi,hj]

#print axioms admissionAssignment
#print axioms clusterAdmission_eval
#print axioms releaseMembership_eval

/-- Fixed missing code blocks. All are called from the actual same machine
state. In particular prepareCandidate must load the physical coefficient and
mismatch words, normalizeFactor must collision-merge and include the advice
constant into the canonical word at 193, and beginInner must load the actual
factor radices after fixed reset and runtime unit generation; beginBatch prepares the
batch services after fixed reset and unit generation; clusterAdmission loads the
local assignment width and controls after the fixed signed-zero row reset.
The polynomial width is physically copied to the signed row, and the
assignment cap is copied from the actual local assignment-width cursor.
The prepared producer entry must load and preserve unary width on port 222.
The two unit commands are concrete and no longer delegated to services.
The proof must discharge exact ordered-prefix contracts for these services. -/
/-- Reuse the idle inner multiplication bank while evaluating local
checks. Preserve the dense truth word at 55 across resetInner, and
retain the selected check-row archive at 59 across all assignments.
Both are cleared at cluster exit before the axis writer reuses them. -/
def guardRegs : Fin 16 → Fin 280 :=
  ![146,147,148,149,150,151,152,153,154,155,156,272,157,158,159,160]
def guardStacks : Fin 20 → Fin 224 :=
  ![115,116,117,55,118,119,120,121,122,123,124,125,126,127,128,
    58,211,59,197,202]
theorem guardRegs_inj : Function.Injective guardRegs := by decide
theorem guardStacks_inj : Function.Injective guardStacks := by decide

def assignmentGuard : Code :=
  ProducerAssignmentGuard.assignmentGuard guardRegs guardStacks

theorem guardAliases :
    ProducerAssignmentGuard.acceptedAt guardRegs = accepted ∧
    guardStacks 15 = 58 ∧ guardStacks 16 = assignment.path ∧
    guardStacks 17 = 59 ∧ guardStacks 18 = eta.path ∧
    guardStacks 19 = gamma.path ∧ guardStacks 3 = 55 := by decide

/-- Relocated physical guard, preserving all outer controller ports and
the running signed cluster sum. The selected check-row archive is
still an explicit prepared-service input, not computed by this guard.
The accepted flag is the original prepared localChecks value. -/
theorem assignmentGuard_eval (p : GIR.Geography.Prepared) (a c : Nat)
    (members bits : List Bool) (es gs : List Nat) (d : Data)
    (hlen : bits.length = members.countP id)
    (he : es.length = p.blocks.length*p.keys.length)
    (hg : gs.length = p.blocks.length*p.keys.length)
    (valid : ∀ r ∈ ProducerLocalCheckSpec.rows p a c,
      (∀ j ∈ r.leftIds, j < members.length) ∧ (∀ j ∈ r.rightIds, j < members.length))
    (h : ProducerAssignmentGuard.Input members bits (ProducerLocalCheckSpec.rows p a c)
      es.reverse gs.reverse (projectState guardRegs guardStacks d)) :
    let truth := ProducerAssignmentWord.dense members bits
    ∃ t e, Eval assignmentGuard t d e ∧
      t ≤ ProducerAssignmentGuard.allowance members truth (ProducerLocalCheckSpec.rows p a c)
        es.reverse gs.reverse (projectState guardRegs guardStacks d)+1 ∧
      e.regs accepted = GIR.Geography.localChecks p
        (GIR.Geography.unpack p.keys.length p.blocks.length (es.map Int.ofNat))
        (GIR.Geography.unpack p.keys.length p.blocks.length (gs.map Int.ofNat))
        a c (fun j => truth[j]!) ∧
      e.stacks 55 = truth ∧
      e.stacks 58 = d.stacks 58 ∧ e.stacks 211 = d.stacks 211 ∧
      e.stacks 59 = d.stacks 59 ∧ e.stacks 197 = d.stacks 197 ∧
      e.stacks 202 = d.stacks 202 ∧
      (∀ i, (∀ j, guardStacks j ≠ i) → e.stacks i = d.stacks i) ∧
      (∀ i, (∀ j, guardRegs j ≠ i) → e.regs i = d.regs i) := by
  dsimp only
  obtain ⟨u,z,hu,hez,hflag,htruth,hf⟩ :=
    ProducerAssignmentGuard.prepared_command_eval p a c members bits es gs
      (projectState guardRegs guardStacks d) hlen he hg valid h
  let e := embedState guardRegs guardStacks d z
  have hs (i : Fin 20) : e.stacks (guardStacks i) = z.stacks i :=
    embedState_stack guardRegs guardStacks d z guardStacks_inj i
  have hr (i : Fin 16) : e.regs (guardRegs i) = z.regs i :=
    embedState_register guardRegs guardStacks d z guardRegs_inj i
  have hsrc (i : Fin 20) (hi : 15 ≤ i.val) :
      e.stacks (guardStacks i) = d.stacks (guardStacks i) :=
    (hs i).trans (hf i hi)
  refine ⟨u+1,e,eval_liftCommand_from_state ProducerAssignmentGuard.command
    15 3 guardRegs guardStacks d guardRegs_inj guardStacks_inj hez,
    by omega,(hr 11).trans hflag,(hs 3).trans htruth,
    hsrc 15 (by decide),hsrc 16 (by decide),hsrc 17 (by decide),
    hsrc 18 (by decide),hsrc 19 (by decide),?_,?_⟩
  · intro i hi
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    exact hi j hj

/-- Clear the three cluster-lived words before the outer axis writer.
All clearing costs are charged by the individual clearProgram traces. -/
def releaseGuardWords : Code :=
  ProducerControl.seqs [.call (StackRoutines.clearProgram 55 274 275),
    releaseMembership,.call (StackRoutines.clearProgram 59 274 275)]

/-- The existing three clear calls, with no semantic reset and no hidden
cost for the incoming words. All other stack and control ports are framed. -/
theorem releaseGuardWords_eval (d : Data) :
    ∃ t e, Eval releaseGuardWords t d e ∧
      t ≤ 2*((d.stacks 55).length+(d.stacks 58).length+(d.stacks 59).length)+9 ∧
      (∀ i : Fin 224, e.stacks i =
        if i ∈ ([55,58,59] : List (Fin 224)) then [] else d.stacks i) ∧
      (∀ i : Fin 280, i ≠ 274 → i ≠ 275 → e.regs i = d.regs i) := by
  obtain ⟨n,e,h,hn,hs,hr⟩ := ProducerFieldLoader.clearMany_eval
    (274 : Fin 280) 275 ([55,58,59] : List (Fin 224)) d
  refine ⟨n,e,h,?_,?_,hr⟩
  · simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero] at hn
    omega
  · intro i
    rw [hs,ProducerFieldLoader.clearManyStacks_apply]

#print axioms releaseGuardWords_eval

#print axioms guardAliases
#print axioms assignmentGuard_eval


/-- Idle inner arithmetic ports provide selector workspace. Stack 56
holds the immutable unfiltered source until final stream production.
Stack 123 is the actual reversed binary color left by clusterAdmission;
stack 57 is the live unary axis, and stack 59 is the guard archive. -/
def selectorRegs (i : Fin 19) : Fin 280 := ⟨146+i.val,by have := i.isLt; omega⟩
def selectorStacks : Fin 21 → Fin 224 :=
  ![115,116,117,118,119,120,121,122,124,57,126,127,123,128,59,
    129,130,131,132,133,56]
theorem selectorRegs_inj : Function.Injective selectorRegs := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  change 146+i.val = 146+j.val at h
  omega
theorem selectorStacks_inj : Function.Injective selectorStacks := by decide

def prepareChecks : Code :=
  liftCommand ProducerSelectorReplay.command 20 14 selectorRegs selectorStacks

theorem selectorAliases :
    selectorStacks 9 = axis.path ∧ selectorStacks 12 = admissionStacks 8 ∧
    selectorStacks 14 = guardStacks 17 ∧ selectorStacks 20 = 56 := by decide

/-- The constructor is fixed; the guard archive is its actual output,
not a supplied service result. The source and live controller words
remain available for every subsequent cluster. -/
theorem prepareChecks_eval (p : GIR.Geography.Prepared) (a c : Nat) (d : Data)
    (valid : ∀ bu ∈ ProducerSelectorArchive.inputs p, ProducerSelectorArchive.Admitted a bu.1 bu.2)
    (h : ProducerSelectorReplay.Ready p a c (projectState selectorRegs selectorStacks d)) :
    ∃ t e, t ≤ ProducerSelectorReplay.allowance p a c (projectState selectorRegs selectorStacks d)+1 ∧
      Eval prepareChecks t d e ∧
      e.stacks 59 = ProducerLocalCheckSpec.archive p a c ∧
      e.stacks 57 = d.stacks 57 ∧ e.stacks 123 = d.stacks 123 ∧ e.stacks 56 = d.stacks 56 ∧
      (∀ i, (∀ j, selectorStacks j ≠ i) → e.stacks i = d.stacks i) ∧
      (∀ i, (∀ j, selectorRegs j ≠ i) → e.regs i = d.regs i) := by
  obtain ⟨t,z,ht,hz,z14,z9,z12,z20,_,_⟩ :=
    ProducerSelectorReplay.command_eval p a c (projectState selectorRegs selectorStacks d) valid h
  let e := embedState selectorRegs selectorStacks d z
  have hs (i : Fin 21) : e.stacks (selectorStacks i) = z.stacks i :=
    embedState_stack selectorRegs selectorStacks d z selectorStacks_inj i
  refine ⟨t+1,e,by omega,eval_liftCommand_from_state ProducerSelectorReplay.command 20 14
    selectorRegs selectorStacks d selectorRegs_inj selectorStacks_inj hz,
    (hs 14).trans z14,(hs 9).trans z9,(hs 12).trans z12,(hs 20).trans z20,?_,?_⟩
  · intro i hi
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    exact hi j hj

/-- The source archive lives on the final-output port during enumeration.
Its cleanup is an actual measured instruction sequence before final
stream construction. -/
def releaseSelectorSource : Code := .call (StackRoutines.clearProgram 56 274 275)

theorem releaseSelectorSource_eval (d : Data) :
    ∃ e, Eval releaseSelectorSource (2*(d.stacks 56).length+3) d e ∧
      e.stacks 56 = [] ∧
      (∀ i, i ≠ 56 → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 274 → i ≠ 275 → e.regs i = d.regs i) := by
  let e : Data := ⟨readRegs d.regs 274 275 none,StackRoutines.clearStacks 56 d.stacks⟩
  refine ⟨e,.call _ (ListRegisterProgram.clear_run 56 274 275 d.regs d.stacks),?_,?_,?_⟩
  · exact StackRoutines.clearStacks_src 56 d.stacks
  · intro i hi
    exact StackRoutines.clearStacks_frame 56 i d.stacks hi
  · intro i hi hj
    exact StackRoutines.readRegs_frame d.regs 274 275 i none hi hj

#print axioms selectorAliases
#print axioms prepareChecks_eval
#print axioms releaseSelectorSource_eval


def clusterAdmissionChecks : Code := .seq clusterAdmission prepareChecks

/-- The binary color is the output of the actual cluster-admission
command. The selected check archive is the output of the actual
selector constructor. No semantic reset is inserted between them. -/
theorem clusterAdmissionChecks_eval (p : GIR.Geography.Prepared) (a c old : Nat) (d : Data)
    (ha : ∀ row ∈ p.placement.variables, a < row.length)
    (valid : ∀ bu ∈ ProducerSelectorArchive.inputs p, ProducerSelectorArchive.Admitted a bu.1 bu.2)
    (h : ProducerClusterReplay.Ready p a c old (projectState admissionRegs admissionStacks d))
    (hsource : d.stacks 56 = ProducerSelectorArchive.source p) :
    ∃ u v m e, Eval clusterAdmission u d m ∧ Eval prepareChecks v m e ∧
      Eval clusterAdmissionChecks (u+v) d e ∧
      u ≤ ProducerClusterReplay.preparationCost (projectState admissionRegs admissionStacks d)+
        ProducerClusterAdmission.allowance p a c old+2 ∧
      v ≤ ProducerSelectorReplay.allowance p a c (projectState selectorRegs selectorStacks m)+1 ∧
      e.stacks 58 = ProducerClusterAdmission.membership p a c ∧
      e.stacks 59 = ProducerLocalCheckSpec.archive p a c ∧
      ProducerControl.MaskReady assignment (fun (_ : Unit) _ => True)
        (ProducerClusterAdmission.width p a c) (ProducerClusterAdmission.width p a c) () e ∧
      e.stacks 54 = d.stacks 54 ∧ e.stacks 56 = d.stacks 56 ∧
      e.stacks 57 = d.stacks 57 ∧ e.stacks 208 = d.stacks 208 := by
  obtain ⟨u,m,hm,hu,m58,_,mready,m54,m57,m208,mcolor,mf,_⟩ :=
    clusterAdmission_eval p a c old d ha h
  have m56 : m.stacks 56 = d.stacks 56 := mf 56 (by decide)
  have ready : ProducerSelectorReplay.Ready p a c (projectState selectorRegs selectorStacks m) :=
    ⟨m56.trans hsource,m57.trans h.axis,mcolor⟩
  obtain ⟨v,e,hv,he,e59,e57,_,e56,ef,er⟩ := prepareChecks_eval p a c m valid ready
  refine ⟨u,v,m,e,hm,he,hm.seq he,hu,hv,
    (ef 58 (by decide)).trans m58,e59,?_,
    (ef 54 (by decide)).trans m54,e56.trans m56,e57.trans m57,
    (ef 208 (by decide)).trans m208⟩
  obtain ⟨down,running,hR,hD,hN,hC,hP,_⟩ := mready
  exact ⟨down,running,(er 263 (by decide)).trans hR,(er 262 (by decide)).trans hD,
    (ef 209 (by decide)).trans hN,(ef 210 (by decide)).trans hC,
    (ef 211 (by decide)).trans hP,trivial⟩

#print axioms clusterAdmissionChecks_eval

structure Services where
  beginBatch : Code
  beginInner : Code
  prepareFactor : Code
  beginRetrieval : Code
  prepareCandidate : Code
  afterCandidate : Code
  normalizeFactor : Code
  predicateFactor : Code
  afterFactor : Code
  afterAssignment : Code
  afterCluster : Code
  afterBatch : Code

def visitCandidate (s : Services) : Code :=
  ProducerControl.seqs [s.prepareCandidate,retrievalTerm,s.afterCandidate]

def visitFactor (s : Services) : Code :=
  ProducerControl.seqs [s.prepareFactor,
    .ite retrievalKind
      (ProducerControl.seqs [s.beginRetrieval,
        ProducerControl.choices candidate (visitCandidate s),s.normalizeFactor])
      s.predicateFactor,
    appendInner,s.afterFactor]

def visitAssignment (s : Services) : Code :=
  .seq assignmentGuard (.ite accepted
    (ProducerControl.seqs [initializeArchive 219,resetInner,innerUnit,s.beginInner,
      ProducerControl.choices factor (visitFactor s),restoreInner,
      clusterStep,s.afterAssignment])
    (.base .skip))

def enumerate (s : Services) : Code :=
  ProducerControl.producer eta axis gamma mask color assignment
    (ProducerControl.seqs [initializeArchive 218,resetOuter,outerUnit,s.beginBatch])
    (ProducerControl.seqs [resetCluster,ProducerInputLoad.clusterWidth,seedSignedControls,clusterAdmissionChecks]) (visitAssignment s)
    (ProducerControl.seqs [appendOuter,s.afterCluster,releaseGuardWords])
    (ProducerControl.seqs [restoreOuter,appendBatch,s.afterBatch])

/-- With fixed physical services this is one fixed finite instruction table,
independent of the instance size and the schedule rate. -/
def command (s : Services) : Code :=
  ProducerControl.seqs [initializeArchive 53,enumerate s,releaseSelectorSource,finishStream]

def compiledProducer (s : Services) := compiled (command s) 0 56

/-- The intentional shared physical boundaries. -/
theorem sharedPorts :
    axis.path = outerStacks 57 ∧
    retrievalStacks 24 = innerAppendStacks 0 ∧
    clusterStacks 0 = outerAppendStacks 0 ∧
    innerAppendStacks 2 = innerRestoreStacks 0 ∧
    outerAppendStacks 2 = outerRestoreStacks 0 ∧
    innerRestoreStacks 2 = clusterStacks (ClusterProductRouting.prodStacks 52) ∧
    outerRestoreStacks 2 = outerStacks 52 ∧
    finalStacks 56 = outerStacks 56 := by decide

/-- A genuine archive append witness, for either physical polynomial handoff.
This theorem consumes the actual word and does not introduce a semantic
state assignment between the producer and its archive. -/
theorem append_on_ports (st : Fin 4 → Fin 224) (hst : Function.Injective st)
    (d : Data) (bits work : List Bool) (acc : List (List Bool))
    (h0 : d.stacks (st 0) = bits) (h1 : d.stacks (st 1) = work)
    (h2 : d.stacks (st 2) = encodeRecords acc) (h3 : d.stacks (st 3) = []) :
    ∃ e, Eval (liftCommand FactorArchiveAppend.command 0 2 frameRegs st)
        (3*bits.length+3+ProducerFramingBudget.recordWriteSteps bits+1) d e ∧
      e.stacks (st 0) = [] ∧ e.stacks (st 1) = work ∧
      e.stacks (st 2) = encodeRecords (bits::acc) ∧ e.stacks (st 3) = [] ∧
      (∀ i, (∀ j, st j ≠ i) → e.stacks i = d.stacks i) ∧
      (∀ i, (∀ j, frameRegs j ≠ i) → e.regs i = d.regs i) := by
  let v := d.regs (frameRegs 0)
  let p := d.regs (frameRegs 1)
  let flag := d.regs (frameRegs 2)
  have hp : projectState frameRegs st d = filterState v p flag bits work (encodeRecords acc) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
  let out := filterState true false flag [] work (encodeRecords (bits::acc)) []
  let e := embedState frameRegs st d out
  have h := FactorArchiveAppend.command_eval bits work acc v p flag
  rw [← hp] at h
  refine ⟨e,eval_liftCommand_from_state FactorArchiveAppend.command 0 2 frameRegs st d
    frameRegs_inj hst h,?_,?_,?_,?_,?_,?_⟩
  · exact embedState_stack frameRegs st d out hst 0
  · exact embedState_stack frameRegs st d out hst 1
  · exact embedState_stack frameRegs st d out hst 2
  · exact embedState_stack frameRegs st d out hst 3
  · intro i hi
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    exact hi j hj


/-- The factor list consumed by the fixed multiplication command is
produced by the measured order-restoration call itself, with the destination
terminator written by the actual two-instruction prefix. -/
theorem restore_on_ports (st : Fin 4 → Fin 224) (hst : Function.Injective st)
    (d : Data) (fs : List (List Bool)) (work : List Bool)
    (h0 : d.stacks (st 0) = encodeRecords fs.reverse) (h1 : d.stacks (st 1) = work)
    (h2 : d.stacks (st 2) = []) (h3 : d.stacks (st 3) = []) :
    ∃ t e, t ≤ 10*(encodeRecords fs).length+3 ∧
      Eval (liftCommand ProducerBatchLink.finishLocal 0 2 frameRegs st) t d e ∧
      e.stacks (st 0) = [] ∧ e.stacks (st 1) = work ∧
      e.stacks (st 2) = encodeRecords fs ∧ e.stacks (st 3) = [] ∧
      (∀ i, (∀ j, st j ≠ i) → e.stacks i = d.stacks i) ∧
      (∀ i, (∀ j, frameRegs j ≠ i) → e.regs i = d.regs i) := by
  let v := d.regs (frameRegs 0)
  let p := d.regs (frameRegs 1)
  let flag := d.regs (frameRegs 2)
  have hp : projectState frameRegs st d = filterState v p flag (encodeRecords fs.reverse) work [] [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
  obtain ⟨u,hu,h⟩ := FactorArchiveAppend.restore_initialized_eval fs work v p flag
  rw [← hp] at h
  let out := filterState false true false [] work (encodeRecords fs) []
  let e := embedState frameRegs st d out
  refine ⟨u+1,e,by omega,eval_liftCommand_from_state ProducerBatchLink.finishLocal 0 2 frameRegs st d
    frameRegs_inj hst h,?_,?_,?_,?_,?_,?_⟩
  · exact embedState_stack frameRegs st d out hst 0
  · exact embedState_stack frameRegs st d out hst 1
  · exact embedState_stack frameRegs st d out hst 2
  · exact embedState_stack frameRegs st d out hst 3
  · intro i hi
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    exact hi j hj

/-- Restore an entire admitted factor archive on the actual inner or outer
ports. Its cost is dominated by the restoration entry of the common
service reserve, not by the size of just one polynomial. The hypotheses
are the physical archive representation and the count/width admissions. -/
theorem restore_factor_archive_eval (st : Fin 4 → Fin 224) (hst : Function.Injective st)
    (R : Nat) (d : Data) (fs : List (List Bool)) (work : List Bool)
    (hcount : fs.length ≤ R)
    (hwidth : ∀ bits ∈ fs, bits.length ≤ 1000*(R+3)^5)
    (h0 : d.stacks (st 0) = encodeRecords fs.reverse) (h1 : d.stacks (st 1) = work)
    (h2 : d.stacks (st 2) = []) (h3 : d.stacks (st 3) = []) :
    ∃ t e, t ≤ (Mathematical.PhysicalServiceArithmetic.reserveCosts R).restoration ∧
      Eval (liftCommand ProducerBatchLink.finishLocal 0 2 frameRegs st) t d e ∧
      e.stacks (st 0) = [] ∧ e.stacks (st 1) = work ∧
      e.stacks (st 2) = encodeRecords fs ∧ e.stacks (st 3) = [] ∧
      (∀ i, (∀ j, st j ≠ i) → e.stacks i = d.stacks i) ∧
      (∀ i, (∀ j, frameRegs j ≠ i) → e.regs i = d.regs i) := by
  obtain ⟨t,e,ht,he,hs0,hs1,hs2,hs3,hst',hr⟩ :=
    restore_on_ports st hst d fs work h0 h1 h2 h3
  let A := 1000*(R+3)^5
  have hlen := encodeRecords_length_le fs A hwidth
  have hvol : (encodeRecords fs).length ≤
      Mathematical.PhysicalServiceArithmetic.factorArchiveVolume A R :=
    Nat.le_trans hlen (Nat.add_le_add_left (Nat.mul_le_mul_left (2*A+2) hcount) 1)
  exact ⟨t,e,Nat.le_trans ht (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hvol) 3),
    he,hs0,hs1,hs2,hs3,hst',hr⟩

#print axioms restore_factor_archive_eval
#print axioms restore_on_ports

#print axioms sharedPorts
#print axioms append_on_ports
end GIR.Complexity.PhysicalProducerComposition
