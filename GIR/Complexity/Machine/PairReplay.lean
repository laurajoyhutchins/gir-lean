import GIR.Complexity.Machine.MeasuredPairInsertion
import GIR.Complexity.Machine.PolynomialRowReplay

/-! Concrete operand replay for the inner polynomial loop. Extend the
qualified 62-register/46-stack pair machine by independent ports:
left archive 46, copy scratch 47, inner source 48, right archive 49,
right replay scratch 50, outer source 51. Inner payload is the actual
right operand at 24; the outer payload is the left archive at 46.
Registers 62--64 and 65--67 are disjoint iterator controls. -/
namespace GIR.Complexity.PairReplay
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open MeasuredPolynomialFold (Term encodeTerm pairStep StepContract)
open InsertionRecordIterator (records)

abbrev Data := StructuredProgram.State 68 52
abbrev Code := Cmd 68 52
def regs : Fin 62 → Fin 68 := Fin.castAdd 6
def stackMap : Fin 46 → Fin 52 := Fin.castAdd 6
theorem regs_inj : Function.Injective regs := Fin.castAdd_injective 62 6
theorem stacks_inj : Function.Injective stackMap := Fin.castAdd_injective 46 6
def view (d : Data) := projectState regs stackMap d

def inner : RecordPrograms.Ports 68 52 where
  tag := 62
  present := 63
  found := 64
  source := 48
  payload := 24
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def outer : RecordPrograms.Ports 68 52 where
  tag := 65
  present := 66
  found := 67
  source := 51
  payload := 46
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def replayPorts : PolynomialRowReplay.ReplayPorts 68 52 where
  inner := inner
  archive := 49
  scratch := 50
  archive_ne_source := by decide
  archive_ne_payload := by decide
  scratch_ne_source := by decide
  scratch_ne_payload := by decide
  archive_ne_scratch := by decide

def copyLeft : Code := .call (StackRoutines.copyProgram 46 35 47 62 63)
def pair : Code := liftCommand MeasuredPairInsertion.command 0 0 regs stackMap
-- Copy uses the inner iterator tag/present registers. Restore them
-- explicitly after the pair, preserving the outer controls.
def restore : Code := .seq (RecordPrograms.atom (.set 62 false))
  (RecordPrograms.atom (.set 63 true))
def command : Code := .seq copyLeft (.seq pair restore)

theorem copyLeft_eval (d : Data) (h35 : d.stacks 35 = []) (h47 : d.stacks 47 = []) :
    ∃ a : Data, Eval copyLeft (7*(d.stacks 46).length+5) d a ∧
      a.stacks = Function.update d.stacks 35 (d.stacks 46) ∧
      a.regs = readRegs d.regs 62 63 none := by
  let a : Data := ⟨readRegs d.regs 62 63 none,StackRoutines.copyStacks 46 35 d.stacks⟩
  refine ⟨a,.call _ (ListRegisterProgram.copy_run 46 35 47 62 63
    (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h47),?_,rfl⟩
  funext i
  by_cases hi : i = 35
  · subst i; simp [a,StackRoutines.copyStacks,h35]
  · simp [a,StackRoutines.copyStacks,hi]

theorem restore_eval (d : Data) :
    ∃ e : Data, Eval restore 2 d e ∧ e.stacks = d.stacks ∧
      e.regs = Function.update (Function.update d.regs 62 false) 63 true := by
  let a := (StructuredProgram.Atom.set (62 : Fin 68) false).eval d
  let e := (StructuredProgram.Atom.set (63 : Fin 68) true).eval a
  exact ⟨e,(Eval.base (StructuredProgram.Eval.atom _ d)).seq
    (Eval.base (StructuredProgram.Eval.atom _ a)),rfl,rfl⟩

/-- The two operand input slots are empty between callbacks. The left
archive remains populated throughout the row. Other outer ports are
preserved by the lifted pair, not copied into the arithmetic workspace. -/
def ready (t : Term) (a : Poly) (d : Data) : Prop :=
  MeasuredPairInsertion.ready a (view d) ∧ d.stacks 35 = [] ∧
  d.stacks 46 = (encodeTerm t).reverse ∧ d.stacks 47 = []

def allowance (H W C D L K N A : Nat) :=
  7*A+8+MeasuredPairInsertion.allowance H W C D L K N

theorem command_eval (H W C D L K N A : Nat) (t u : Term) (p : Poly) (d : Data)
    (hd : ready t p d) (hu : d.stacks 24 = (encodeTerm u).reverse)
    (hf : d.regs 64 = false)
    (hlen : t.1.length = u.1.length) (hw : t.1.length ≤ W)
    (hx : ∀ x ∈ t.1, x ≤ 2^H) (hy : ∀ y ∈ u.1, y ≤ 2^H)
    (hc : t.2.natAbs ≤ 2^C) (hv : u.2.natAbs ≤ 2^C)
    (hz : (t.2*u.2).natAbs ≤ 2^D)
    (hp : ∀ x ∈ p, x.2.natAbs ≤ 2^D)
    (hL : ∀ x ∈ p, (encodeTerm x).length ≤ L)
    (hk : (InsertionKeyMachine.keyPayload (List.zipWith (·+·) t.1 u.1)).length ≤ K)
    (hN : p.length ≤ N) (hA : (encodeTerm t).length ≤ A) :
    ∃ n e, Eval command n d e ∧ n ≤ allowance H W C D L K N A ∧
      ready t (pairStep t p u) e ∧ e.stacks 24 = [] ∧
      e.regs 62 = false ∧ e.regs 63 = true ∧ e.regs 64 = false ∧
      (∀ i : Fin 52, 46 ≤ i.val → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 68, 65 ≤ i.val → e.regs i = d.regs i) := by
  rcases hd with ⟨hready,h35,h46,h47⟩
  obtain ⟨a,ha,has,har⟩ := copyLeft_eval d h35 h47
  have hview : MeasuredPairInsertion.ready p (view a) := by
    rcases hready with ⟨h0,h10,hlo,h36,hhi⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · change a.stacks 0 = _
      rw [has,Function.update_of_ne (by decide : (0 : Fin 52) ≠ 35)]
      exact h0
    · change a.stacks 10 = _
      rw [has,Function.update_of_ne (by decide : (10 : Fin 52) ≠ 35)]
      exact h10
    · intro i hi h0' h10'
      change a.stacks (stackMap i) = []
      rw [has,Function.update_of_ne (by intro h; have hh := congrArg Fin.val h; change i.val = 35 at hh; omega)]
      exact hlo i hi h0' h10'
    · change a.stacks 36 = _
      rw [has,Function.update_of_ne (by decide : (36 : Fin 52) ≠ 35)]
      exact h36
    · intro i hi h24 h35' h36'
      change a.stacks (stackMap i) = []
      rw [has,Function.update_of_ne (by intro h; apply h35'; apply Fin.ext; have hh := congrArg (fun j : Fin 52 => j.val) h; exact hh)]
      exact hhi i hi h24 h35' h36'
  have ha35 : (view a).stacks 35 = (termWords binaryNat t).payload.reverse := by
    change a.stacks 35 = _
    rw [has,Function.update_self]
    exact h46
  have ha24 : (view a).stacks 24 = (termWords binaryNat u).payload.reverse := by
    change a.stacks 24 = _
    rw [has,Function.update_of_ne (by decide : (24 : Fin 52) ≠ 35)]
    exact hu
  obtain ⟨m,b,hb,hm,hbr,hb24,hb35⟩ :=
    MeasuredPairInsertion.command_eval H W C D L K N t.1 u.1 t.2 u.2 p (view a)
      hview ha35 ha24 hlen hw hx hy hc hv hz hp hL hk hN
  let z := embedState regs stackMap a b
  have hz' := eval_liftCommand_from_state MeasuredPairInsertion.command 0 0
    regs stackMap a regs_inj stacks_inj hb
  have hst (i : Fin 52) (hi : 46 ≤ i.val) : z.stacks i = d.stacks i := by
    have hf' : ¬ ∃ j, stackMap j = i := by
      rintro ⟨j,hj⟩
      have hh := congrArg Fin.val hj
      change j.val = i.val at hh
      omega
    rw [show z.stacks i = a.stacks i from embedState_stack_frame regs stackMap a b i hf',has]
    apply Function.update_of_ne
    intro h; rw [h] at hi; omega
  have hrg (i : Fin 68) (hi : 64 ≤ i.val) : z.regs i = d.regs i := by
    have hf' : ¬ ∃ j, regs j = i := by
      rintro ⟨j,hj⟩
      have hh := congrArg Fin.val hj
      change j.val = i.val at hh
      omega
    rw [show z.regs i = a.regs i from embedState_register_frame regs stackMap a b i hf',har]
    have h62 : i ≠ 62 := by intro h; rw [h] at hi; omega
    have h63 : i ≠ 63 := by intro h; rw [h] at hi; omega
    simp [readRegs,h62,h63]
  obtain ⟨e,he,hes,her⟩ := restore_eval z
  have hview' : view z = b := projectState_embed regs stackMap a b regs_inj stacks_inj
  have hvst : (view e).stacks = b.stacks := by
    funext i
    change e.stacks (stackMap i) = b.stacks i
    rw [hes]
    exact embedState_stack regs stackMap a b stacks_inj i
  have hA' : (d.stacks 46).length ≤ A := by rw [h46,List.length_reverse]; exact hA
  refine ⟨_,e,ha.seq (hz'.seq he),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold allowance
    omega
  · refine ⟨?_,?_,?_,?_⟩
    · unfold MeasuredPairInsertion.ready at hbr ⊢
      rw [hvst]
      exact hbr
    · change (view e).stacks 35 = _
      rw [hvst]; exact hb35
    · rw [hes,hst 46 (by decide)]; exact h46
    · rw [hes,hst 47 (by decide)]; exact h47
  · change (view e).stacks 24 = _
    rw [hvst]; exact hb24
  · simp [her]
  · simp [her]
  · simp [her,hrg 64 (by decide),hf]
  · intro i hi
    rw [hes,hst i hi]
  · intro i hi
    have h62 : i ≠ 62 := by intro h; rw [h] at hi; omega
    have h63 : i ≠ 63 := by intro h; rw [h] at hi; omega
    simp [her,h62,h63,hrg i (by omega)]

#print axioms copyLeft_eval
#print axioms restore_eval
#print axioms command_eval
end GIR.Complexity.PairReplay
