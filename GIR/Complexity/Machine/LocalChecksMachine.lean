import GIR.Complexity.Machine.LocalHintEquation
import GIR.Complexity.Machine.OrderedPolynomialFold
import GIR.Geography.Prepared

/-! Local consistency is a list of actual count equations. Each slot
contributes one Boolean indicator, not a precomputed count or acceptance
bit. The machine tallies and compares each equation and conjoins the
answers. Preparing the slot indicators is a separate upstream input
production obligation. -/
namespace GIR.Complexity.LocalChecksMachine
open GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open LocalHintEquation (Equation countWord holds payload)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

structure Row where
  offset : Int
  flags : List Bool
def Row.value (r : Row) : Int := r.offset + (r.flags.filter id).length
def rowEquation (r : Row) (z : Int) : Equation :=
  ⟨r.flags ++ List.replicate (r.offset-z).toNat true, List.replicate (z-r.offset).toNat true⟩

theorem holds_count (e : Equation) :
    holds e = decide ((e.left.filter id).length = (e.right.filter id).length) := by
  unfold holds countWord
  by_cases h : (e.left.filter id).length = (e.right.filter id).length
  · simp [h]
  · have hn : List.replicate (e.left.filter id).length true ≠ List.replicate (e.right.filter id).length true := by
      intro he; apply h; simpa using congrArg List.length he
    simp [h,hn]

theorem rowEquation_holds (r : Row) (z : Int) : holds (rowEquation r z) = decide (r.value = z) := by
  rw [holds_count]
  simp only [rowEquation,List.filter_append,List.length_append,List.filter_replicate,id,if_true,List.length_replicate,Row.value]
  by_cases h : r.offset + (r.flags.filter id).length = z
  · have he : (r.flags.filter id).length + (r.offset-z).toNat = (z-r.offset).toNat := by omega
    simp [h,he]
  · have hn : (r.flags.filter id).length + (r.offset-z).toNat ≠ (z-r.offset).toNat := by omega
    simp [h,hn]

def vectorEquations (rows : List Row) (zs : List Int) : List Equation :=
  ⟨List.replicate rows.length true,List.replicate zs.length true⟩ ::
    (rows.zip zs).map fun (r,z) => rowEquation r z

theorem zip_eq (rows : List Row) (zs : List Int) :
    (((rows.zip zs).map fun (r,z) => rowEquation r z).all holds &&
      decide (rows.length = zs.length)) = decide (rows.map Row.value = zs) := by
  induction rows generalizing zs with
  | nil => cases zs <;> simp [rowEquation]
  | cons r rs ih =>
    cases zs with
    | nil => simp
    | cons z zs =>
      by_cases h : r.value = z
      · simpa [rowEquation_holds,h,Bool.and_assoc] using ih zs
      · simp [rowEquation_holds,h]

theorem vectorEquations_holds (rows : List Row) (zs : List Int) :
    (vectorEquations rows zs).all holds = decide (rows.map Row.value = zs) := by
  unfold vectorEquations
  rw [List.all_cons, holds_count]
  simp only [List.filter_replicate,id,if_true,List.length_replicate]
  rw [Bool.and_comm]
  simpa using zip_eq rows zs

def slotFlags (b : List Slot) (x : Nat → Bool) (side : Slot → Bool) (u : Mask) : List Bool :=
  b.map fun s => side s && disjoint u s.mask && x s.edge.2

theorem slotFlags_count (b : List Slot) (x : Nat → Bool) (side : Slot → Bool) (u : Mask) :
    ((slotFlags b x side u).filter id).length =
      (b.filter fun s => side s && disjoint u s.mask && x s.edge.2).length := by
  simp [slotFlags,List.filter_map,Function.comp_def]

def leftRows (p : Prepared) (b : List Slot) (axis : Nat) (x : Nat → Bool) : List Row :=
  p.keys.map fun u => ⟨0,slotFlags b x (fun s => !s.mask[axis]!) u⟩
def rightRows (p : Prepared) (b : List Slot) (axis : Nat) (x : Nat → Bool) (gamma : List Int) : List Row :=
  List.zipWith (fun z u => ⟨z,slotFlags b x (fun s => s.mask[axis]!) u⟩) gamma p.keys

theorem leftRows_value (p : Prepared) (b : List Slot) (axis : Nat) (x : Nat → Bool) :
    (leftRows p b axis x).map Row.value = hintVector p.keys b x (fun s => !s.mask[axis]!) := by
  simp [leftRows,Row.value,hintVector,List.map_map,Function.comp_def,slotFlags_count]

theorem rightRows_value (p : Prepared) (b : List Slot) (axis : Nat) (x : Nat → Bool)
    (gamma : List Int) :
    (rightRows p b axis x gamma).map Row.value =
      List.zipWith (·+·) gamma (hintVector p.keys b x (fun s => s.mask[axis]!)) := by
  simp [rightRows,Row.value,hintVector,List.map_zipWith,List.zipWith_map_right,slotFlags_count]

def blockEquations (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (x : Nat → Bool) (b : List Slot) (i : Nat) : List Equation :=
  match b.head? with
  | none => []
  | some s =>
    (if color = s.labels.1[axis]! then vectorEquations (leftRows p b axis x) gamma[i]! else []) ++
    (if color = s.labels.2[axis]! then vectorEquations (rightRows p b axis x gamma[i]!) eta[i]! else [])

def equations (p : Prepared) (eta gamma : Hints) (axis color : Nat) (x : Nat → Bool) : List Equation :=
  p.blocks.zipIdx.flatMap fun (b,i) => blockEquations p eta gamma axis color x b i

theorem equations_exact (p : Prepared) (eta gamma : Hints) (axis color : Nat) (x : Nat → Bool) :
    (equations p eta gamma axis color x).all holds = localChecks p eta gamma axis color x := by
  unfold equations localChecks
  rw [List.all_flatMap]
  congr 1
  funext z
  rcases z with ⟨b,i⟩
  cases b with
  | nil => rfl
  | cons s b =>
    by_cases hl : color = s.labels.1[axis]! <;> by_cases hr : color = s.labels.2[axis]! <;>
      simp [blockEquations,hl,hr,vectorEquations_holds,leftRows_value,rightRows_value,
        beq_iff_eq]

abbrev Data := PacketProducer.Data 8 7
abbrev Code := PacketProducer.Code 8 7
def outer := PacketProducer.outer 8 7
def accumulator : Fin 10 := 9
def test : Code := PacketProducer.command LocalHintEquation.command LocalHintEquation.inputPort
  LocalHintEquation.outputPort
def atom (a : StructuredProgram.Atom 14 10) : Code := .base (.atom a)
def combine : Code :=
  .seq (atom (.pop 8 8 9))
    (.seq (atom (.pop accumulator 10 9))
      (.seq (atom (.band 10 10 8)) (atom (.push accumulator 10))))
def callback : Code := .seq test combine
def command : Code := RecordPrograms.iterate outer callback
def ready (a : Data) (b : Bool) : Prop := PacketProducer.clean a ∧ a.stacks accumulator = [b]
def step (b : Bool) (e : Equation) : Bool := b && holds e
def cost (e : Equation) : Nat :=
  PacketProducer.allowance 7 (payload e) [holds e] (LocalHintEquation.allowance e)+4

theorem combine_eval (a : Data) (b v : Bool)
    (hp : a.stacks 8 = [v]) (ha : a.stacks accumulator = [b]) :
    ∃ z, Eval combine 4 a z ∧ z.stacks 8 = [] ∧
      z.stacks accumulator = [b && v] ∧
      (∀ i : Fin 10, i ≠ 8 → i ≠ accumulator → z.stacks i = a.stacks i) ∧
      (∀ j : Fin 14, 11 ≤ j.val → z.regs j = a.regs j) := by
  let c := (StructuredProgram.Atom.pop (8 : Fin 10) (8 : Fin 14) 9).eval a
  let d := (StructuredProgram.Atom.pop accumulator (10 : Fin 14) 9).eval c
  let e := (StructuredProgram.Atom.band (10 : Fin 14) 10 8 :
    StructuredProgram.Atom 14 10).eval d
  let z := (StructuredProgram.Atom.push accumulator (10 : Fin 14)).eval e
  refine ⟨z,(Eval.base (.atom _ a)).seq ((Eval.base (.atom _ c)).seq
    ((Eval.base (.atom _ d)).seq (Eval.base (.atom _ e)))),?_,?_,?_,?_⟩
  · simp [z,e,d,c,accumulator,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,hp,ha]
  · simp [z,e,d,c,accumulator,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,hp,ha]
  · intro i h8 h9
    simp [z,e,d,c,accumulator,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,h8,h9]
  · intro j hj
    have h8 : j ≠ 8 := by intro h; subst j; omega
    have h9 : j ≠ 9 := by intro h; subst j; omega
    have h10 : j ≠ 10 := by intro h; subst j; omega
    simp [z,e,d,c,accumulator,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,h8,h9,h10]

theorem callback_eval (e : Equation) (b : Bool) (a : Data)
    (ha : ready a b) (hp : a.stacks 8 = (payload e).reverse) :
    ∃ t z, Eval callback t a z ∧ t ≤ cost e ∧ ready z (step b e) ∧
      z.stacks 7 = a.stacks 7 ∧ z.stacks 8 = [] ∧
      (∀ j : Fin 14, 11 ≤ j.val → z.regs j = a.regs j) := by
  obtain ⟨t,c,he,ht,hclean,hpay,hframe,hreg⟩ :=
    PacketProducer.command_eval LocalHintEquation.command LocalHintEquation.inputPort
      LocalHintEquation.outputPort (payload e) [holds e] (LocalHintEquation.allowance e)
      a ha.1 hp (LocalHintEquation.command_eval e)
  obtain ⟨z,hz,hz8,hz9,hzf,hzr⟩ := combine_eval c b (holds e)
    (by simpa using hpay) ((hframe 9 (by decide) (by decide)).trans ha.2)
  refine ⟨t+4,z,he.seq hz,by unfold cost; omega,⟨?_,hz9⟩,
    (hzf 7 (by decide) (by decide)).trans (hframe 7 (by decide) (by decide)),hz8,
    fun j hj => (hzr j hj).trans (hreg j hj)⟩
  intro i
  exact (hzf (PacketProducer.localStacks 7 i)
    (PacketProducer.local_ne_external i 8 (by decide))
    (PacketProducer.local_ne_external i 9 (by decide))).trans (hclean i)

theorem ready_state (a : Data) (b v pr f : Bool) (src out : List Bool) (h : ready a b) :
    ready (RecordPrograms.state outer a v pr f src out) b := by
  refine ⟨?_,?_⟩
  · intro i
    exact (RecordPrograms.state_stack_frame outer a v pr f src out (PacketProducer.localStacks 7 i)
      (PacketProducer.local_ne_external i 7 (by decide))
      (PacketProducer.local_ne_external i 8 (by decide))).trans (h.1 i)
  · exact (RecordPrograms.state_stack_frame outer a v pr f src out accumulator
      (by decide) (by decide)).trans h.2

theorem fold_all (es : List Equation) (b : Bool) :
    es.foldl step b = (b && es.all holds) := by
  induction es generalizing b with
  | nil => simp
  | cons e es ih => simp [step,ih,Bool.and_assoc]

/-- The physical checker visits every required equation and computes the
acceptance bit. The input is not filtered to accepted assignments. -/
theorem command_eval (es : List Equation) (a : Data) (ha : ready a true)
    (suffix : List Bool) (v pr f : Bool) :
    ∃ t z, Eval command t
        (RecordPrograms.state outer a v pr f (encodeRecords (es.map payload)++suffix) []) z ∧
      t ≤ 3+MeasuredPolynomialFold.budget payload cost es ∧
      ready z (es.all holds) ∧ z.stacks 7 = suffix ∧ z.stacks 8 = [] := by
  have hc : OrderedPolynomialFold.PrefixContract outer callback payload step ready cost es true := by
    intro pre e rest hsplit base tail hb
    let c := RecordPrograms.state outer base false true false tail (payload e).reverse
    obtain ⟨t,z,he,ht,hz,hsrc,hpay,hregs⟩ := callback_eval e _ c
      (ready_state base _ false true false tail (payload e).reverse hb)
      (RecordPrograms.state_payload _ _ _ _ _ _ _)
    refine ⟨t,z,ht,hz,?_⟩
    rw [RecordPrograms.state_eq_self outer z false true false tail []
      ((hregs 11 (by decide)).trans (RecordPrograms.state_tag _ _ _ _ _ _ _))
      ((hregs 12 (by decide)).trans (RecordPrograms.state_present _ _ _ _ _ _ _))
      ((hregs 13 (by decide)).trans (RecordPrograms.state_found _ _ _ _ _ _ _))
      (hsrc.trans (RecordPrograms.state_source _ _ _ _ _ _ _)) hpay]
    exact he
  obtain ⟨t,next,ht,hn,he⟩ := OrderedPolynomialFold.iterate_eval outer callback payload step ready
    cost es true hc suffix a ha v pr f
  have hn' : ready next (es.all holds) := by simpa only [fold_all,Bool.true_and] using hn
  exact ⟨t,_,he,ht,ready_state next _ false true false suffix [] hn',
    RecordPrograms.state_source _ _ _ _ _ _ _,RecordPrograms.state_payload _ _ _ _ _ _ _⟩

theorem geographic_eval (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (x : Nat → Bool) (a : Data) (ha : ready a true) (suffix : List Bool) (v pr f : Bool) :
    let es := equations p eta gamma axis color x
    ∃ t z, Eval command t
        (RecordPrograms.state outer a v pr f (encodeRecords (es.map payload)++suffix) []) z ∧
      t ≤ 3+MeasuredPolynomialFold.budget payload cost es ∧
      ready z (localChecks p eta gamma axis color x) ∧ z.stacks 7 = suffix ∧ z.stacks 8 = [] := by
  simpa only [equations_exact] using command_eval (equations p eta gamma axis color x) a ha suffix v pr f

#print axioms rowEquation_holds
#print axioms vectorEquations_holds
#print axioms equations_exact
#print axioms command_eval
#print axioms geographic_eval
end GIR.Complexity.LocalChecksMachine
