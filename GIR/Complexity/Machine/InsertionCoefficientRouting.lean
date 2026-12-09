import GIR.Complexity.Machine.ProducerCoefficientCanonical
import GIR.Complexity.Machine.InsertionKeyMachine
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Actual port-level connection between the insertion search and its
coefficient arithmetic. The first twelve stack and sixteen register
positions retain the insertion iterator's layout. The matching magnitude
is on stack 4 and its sign is register 12. Incoming magnitude/sign are
stack 12/register 24. Output magnitude/sign are stack 13/register 25.
All arithmetic scratch has a fixed allocation. -/
namespace GIR.Complexity.InsertionCoefficientRouting
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic

abbrev Data := StructuredProgram.State 32 24
abbrev Code := Cmd 32 24

def regs : Fin 14 → Fin 32 := ![16,17,18,19,20,21,22,23,24,12,25,26,27,28]
def stackMap : Fin 8 → Fin 24 := ![12,4,13,14,15,16,17,18]
theorem regs_inj : Function.Injective regs := by decide
theorem stacks_inj : Function.Injective stackMap := by decide

def ready (d : Data) : Prop :=
  ∀ i : Fin 8, 2 ≤ i.val → d.stacks (stackMap i) = []

def add : Code := liftCommand ProducerCoefficientCanonical.command 0 0 regs stackMap

def signedValue := ProducerCoefficientMachine.signedValue

/-- A canonical signed magnitude with no negative zero is the unique
representation of its signed value. This is a mathematical identification
of an actual arithmetic output, not an encoder used by the machine. -/
theorem canonical_identification (m : Nat) (sign : Bool) (c : Int)
    (hz : m = 0 → sign = false)
    (hv : signedValue sign (binaryNat m) = c) :
    m = c.natAbs ∧ sign = decide (c < 0) := by
  unfold signedValue ProducerCoefficientMachine.signedValue at hv
  rw [BatchRecordModel.binaryNat_toNat] at hv
  cases sign with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at hv
    rw [← hv]
    simp
  | true =>
    simp only [ite_true] at hv
    have hm : m ≠ 0 := by
      intro h
      have hh := hz h
      cases hh
    rw [← hv]
    constructor
    · simp
    · have hp : 0 < (m : Int) := by exact_mod_cast Nat.pos_of_ne_zero hm
      simp [Nat.pos_of_ne_zero hm]

theorem input_value (c : Int) :
    signedValue (decide (c < 0)) (binaryNat c.natAbs) = c := by
  have h := termWords_term binaryNat BatchRecordModel.binaryNat_toNat ([],c)
  exact congrArg Prod.snd h

theorem add_eval (d : Data) (hready : ready d) (c v : Int)
    (hc : d.stacks 12 = binaryNat c.natAbs)
    (hv : d.stacks 4 = binaryNat v.natAbs)
    (hsc : d.regs 24 = decide (c < 0))
    (hsv : d.regs 12 = decide (v < 0)) :
    ∃ (t : Nat) (e : Data), Eval add t d e ∧
      t ≤ 100*((d.stacks 12).length+(d.stacks 4).length+1)^2+
        134*((d.stacks 12).length+(d.stacks 4).length+1)+60 ∧
      e.stacks = Function.update d.stacks 13 (binaryNat (c+v).natAbs) ∧
      e.regs 25 = decide (c+v < 0) ∧
      e.regs 24 = d.regs 24 ∧ e.regs 12 = d.regs 12 ∧
      e.regs 4 = d.regs 4 := by
  let a := projectState regs stackMap d
  have ha : ProducerCoefficientMachine.ready a := hready
  obtain ⟨t,b,m,he,ht,hs,hval,hzero,h8,h9⟩ :=
    ProducerCoefficientCanonical.command_eval a ha
  have hb2 : b.stacks 2 = binaryNat m := by rw [hs]; simp
  have hvalue : signedValue (b.regs 10) (binaryNat m) = c+v := by
    rw [← hb2]
    change ProducerCoefficientMachine.signedValue (b.regs 10) (b.stacks 2) = c+v
    rw [hval]
    change signedValue (d.regs 24) (d.stacks 12)+signedValue (d.regs 12) (d.stacks 4) = c+v
    rw [hc,hv,hsc,hsv,input_value,input_value]
  obtain ⟨hm,hsg⟩ := canonical_identification m (b.regs 10) (c+v) hzero hvalue
  let e := embedState regs stackMap d b
  have he' : Eval add (t+1) d e :=
    eval_liftCommand_from_state ProducerCoefficientCanonical.command 0 0 regs stackMap d
      regs_inj stacks_inj he
  refine ⟨t+1,e,he',?_,?_,?_,?_,?_,?_⟩
  · exact Nat.add_le_add_right ht 1
  · funext i
    by_cases hi : i = 13
    · subst i
      have hh := embedState_stack regs stackMap d b stacks_inj 2
      change e.stacks 13 = b.stacks 2 at hh
      rw [hh,hb2,hm,Function.update_self]
    rw [Function.update_of_ne hi]
    by_cases h : ∃ j : Fin 8, stackMap j = i
    · obtain ⟨j,rfl⟩ := h
      have hj : j ≠ 2 := by intro h; subst j; exact hi rfl
      rw [embedState_stack regs stackMap d b stacks_inj j,hs,Function.update_of_ne hj]
      rfl
    · exact embedState_stack_frame regs stackMap d b i h
  · exact (embedState_register regs stackMap d b regs_inj 10).trans hsg
  · exact (embedState_register regs stackMap d b regs_inj 8).trans h8
  · exact (embedState_register regs stackMap d b regs_inj 9).trans h9
  · exact embedState_register_frame regs stackMap d b 4 (by decide)

-- The no-match branch supplies the additive identity by two actual bit
-- instructions; there is no precomputed replacement record.
def zeroState (d : Data) : Data :=
  ⟨Function.update d.regs 12 false,Function.update d.stacks 4 [false]⟩

def supplyZero : Code :=
  .seq (.base (.atom (.set 12 false))) (.base (.atom (.push 4 12)))

theorem supplyZero_eval (d : Data) (h : d.stacks 4 = []) :
    Eval supplyZero 2 d (zeroState d) := by
  let a := (StructuredProgram.Atom.set (12 : Fin 32) false).eval d
  let b := (StructuredProgram.Atom.push (4 : Fin 24) (12 : Fin 32)).eval a
  have he : Eval supplyZero 2 d b :=
    (Eval.base (StructuredProgram.Eval.atom _ d)).seq (Eval.base (StructuredProgram.Eval.atom _ a))
  have hb : b = zeroState d := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      simp [b,a,zeroState,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr]
    · funext i
      by_cases hi : i = 4 <;>
        simp [b,a,zeroState,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg,execInstr,h,hi]
  rwa [hb] at he

/-- Branch on the search's actual hit bit. In the exhausted branch the
old coefficient is zero, represented by a physical push. -/
def command : Code := .ite 4 add (.seq supplyZero add)

theorem exhausted_eval (d : Data) (hready : ready d) (c : Int)
    (hc : d.stacks 12 = binaryNat c.natAbs)
    (hsc : d.regs 24 = decide (c < 0))
    (hmiss : d.regs 4 = false) (hempty : d.stacks 4 = []) :
    ∃ (t : Nat) (e : Data), Eval command t d e ∧
      t ≤ 100*((d.stacks 12).length+2)^2+134*((d.stacks 12).length+2)+63 ∧
      e.stacks 13 = binaryNat c.natAbs ∧ e.regs 25 = decide (c < 0) ∧
      (∀ i : Fin 24, i ≠ 4 → i ≠ 13 → e.stacks i = d.stacks i) := by
  let a := zeroState d
  have ha : ready a := by
    intro i hi
    have hn : stackMap i ≠ 4 := by
      intro hh
      fin_cases i <;> simp_all [stackMap]
    simp [a,zeroState,hn,hready i hi]
  obtain ⟨t,e,he,ht,hs,hsg,_,_,_⟩ := add_eval a ha c 0
    (by simp [a,zeroState,hc])
    (by simp [a,zeroState,binaryNat_zero])
    (by simp [a,zeroState,hsc])
    (by simp [a,zeroState])
  refine ⟨2+t+1,e,Eval.ite_false hmiss ((supplyZero_eval d hempty).seq he),?_,?_,?_,?_⟩
  · have h12 : a.stacks 12 = d.stacks 12 := by simp [a,zeroState]
    have h4 : (a.stacks 4).length = 1 := by simp [a,zeroState]
    rw [h12,h4] at ht
    have hw : (d.stacks 12).length+1+1 = (d.stacks 12).length+2 := by omega
    rw [hw] at ht
    omega
  · simp [hs]
  · simpa using hsg
  · intro i h4 h13
    simp [hs,a,zeroState,h4,h13]

#print axioms canonical_identification
#print axioms input_value
#print axioms add_eval
#print axioms supplyZero_eval
#print axioms exhausted_eval
end GIR.Complexity.InsertionCoefficientRouting
