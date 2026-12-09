import GIR.Complexity.Machine.ProducerFieldSequence
import GIR.Complexity.Machine.PacketProducer
import OAI.Algorithms.SubexponentialSAT.ExecClauseCost39Lift

/-! Physical equality of two nonnegative sums of individual Boolean
contributions. Input is the contribution words, not either sum and not
a precomputed equality bit. The unary representation costs one cell per
contribution and is appropriate for admitted block-local hint counts. -/
namespace GIR.Complexity.LocalHintEquation
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open ExecClauseCost (membershipEqProgram membershipEq_eval)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

structure Equation where
  left : List Bool
  right : List Bool

def countWord (xs : List Bool) : List Bool :=
  List.replicate (xs.filter id).length true
def holds (e : Equation) : Bool := decide (countWord e.left = countWord e.right)
def payload (e : Equation) : List Bool := encodeRecords [e.left,e.right]

namespace Tally
abbrev Data := State 2 2
abbrev Code := Cmd 2 2
def state (r : Fin 2 → Bool) (xs ys : List Bool) : Data := ⟨r,![xs,ys]⟩
def ready (r : Fin 2 → Bool) (xs ys : List Bool) : Data :=
  state (readRegs r 0 1 xs.head?) xs ys
def atom (a : StructuredProgram.Atom 2 2) : Code := .base (.atom a)
def peek : Code := atom (.peek 0 0 1)
def body : Code := .seq (atom (.pop 0 0 1))
  (.seq (.ite 0 (atom (.push 1 0)) (.base .skip)) peek)
def loop : Code := .while 1 body
def command : Code := .seq peek loop

theorem peek_eval (r : Fin 2 → Bool) (xs ys : List Bool) :
    Eval peek 1 (state r xs ys) (ready r xs ys) := by
  cases xs <;> exact .base (.atom _ _)

theorem body_eval (r : Fin 2 → Bool) (x : Bool) (xs ys : List Bool) :
    ∃ t q, Eval body t (ready r (x::xs) ys)
      (ready q xs (if x then true::ys else ys)) ∧ t ≤ 4 := by
  let a := (StructuredProgram.Atom.pop (0 : Fin 2) (0 : Fin 2) 1).eval
    (ready r (x::xs) ys)
  have ha : a = state a.regs xs ys := by
    apply congrArg₂ State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  have hb : a.regs 0 = x := rfl
  cases x
  · have hpop : Eval (atom (.pop 0 0 1)) 1 (ready r (false::xs) ys)
        (state a.regs xs ys) := by
      rw [← ha]
      exact .base (.atom _ _)
    have hskip : Eval (.ite 0 (atom (.push 1 0)) (.base .skip)) 1
        (state a.regs xs ys) (state a.regs xs ys) :=
      Eval.ite_false hb (.base (.skip _))
    exact ⟨3,a.regs,hpop.seq (hskip.seq (peek_eval _ _ _)),by decide⟩
  · let b := (StructuredProgram.Atom.push (1 : Fin 2) (0 : Fin 2)).eval a
    have hb' : b = state b.regs xs (true::ys) := by
      apply congrArg₂ State.mk
      · rfl
      · funext i
        fin_cases i <;> simp [b,a,ready,state,StructuredProgram.Atom.eval,
          StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs]
    have hpop : Eval (atom (.pop 0 0 1)) 1 (ready r (true::xs) ys) a :=
      .base (.atom _ _)
    have hpush : Eval (.ite 0 (atom (.push 1 0)) (.base .skip)) 2 a b :=
      Eval.ite_true hb (.base (.atom _ _))
    have hpeek : Eval peek 1 b (ready b.regs xs (true::ys)) := by
      rw [hb']; exact peek_eval _ _ _
    exact ⟨4,b.regs,hpop.seq (hpush.seq hpeek),by decide⟩

theorem loop_eval (r : Fin 2 → Bool) (xs ys : List Bool) :
    ∃ t q, Eval loop t (ready r xs ys) (ready q [] (countWord xs++ys)) ∧
      t ≤ 5*xs.length+1 := by
  induction xs generalizing r ys with
  | nil =>
    exact ⟨1,r,by simpa [countWord] using
      (Eval.while_false (body := body) (test := 1) (a := ready r [] ys) (by rfl)),by simp⟩
  | cons x xs ih =>
    obtain ⟨t,q,he,ht⟩ := body_eval r x xs ys
    obtain ⟨u,z,hz,hu⟩ := ih q (if x then true::ys else ys)
    have heq : countWord xs ++ (if x then true::ys else ys) =
        countWord (x::xs) ++ ys := by
      cases x
      · simp [countWord]
      · simp only [countWord,List.filter_cons, id, if_true,List.length_cons]
        simp [List.replicate_succ',List.append_assoc]
    rw [heq] at hz
    refine ⟨t+u+1,z,Eval.while_true (by rfl) he hz,?_⟩
    simp only [List.length_cons]
    omega

theorem command_eval (r : Fin 2 → Bool) (xs ys : List Bool) :
    ∃ t q, Eval command t (state r xs ys) (ready q [] (countWord xs++ys)) ∧
      t ≤ 5*xs.length+2 := by
  obtain ⟨t,q,he,ht⟩ := loop_eval r xs ys
  exact ⟨1+t,q,(peek_eval r xs ys).seq he,by omega⟩
end Tally

abbrev Data := State 8 7
abbrev Code := Cmd 8 7
def inputPort : Fin 7 := 5
def outputPort : Fin 7 := 4
def loader : RecordPrograms.Ports 8 7 where
  source := inputPort
  payload := 6
  tag := 0
  present := 1
  found := 2
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide
def fields (e : Equation) : List (Fin 7 × List Bool) := [(0,e.left),(2,e.right)]
def load : Code := ProducerFieldLoader.loadFields loader [0,2]
def tallyRegs : Fin 2 → Fin 8 := Fin.castAdd 6
def leftStacks : Fin 2 → Fin 7 := ![0,1]
def rightStacks : Fin 2 → Fin 7 := ![2,3]
def left : Code := liftCommand Tally.command 0 1 tallyRegs leftStacks
def right : Code := liftCommand Tally.command 0 1 tallyRegs rightStacks
def compareRegs : Fin 7 → Fin 8 := Fin.castAdd 1
def compareStacks : Fin 5 → Fin 7 := Fin.castAdd 2
def compare : Code := liftCommand (.call membershipEqProgram) 1 3 compareRegs compareStacks
def emit : Code := .base (.atom (.push outputPort 4))
def command : Code := .seq load (.seq left (.seq right (.seq compare emit)))

theorem tally_eval (ports : Fin 2 → Fin 7) (hp : Function.Injective ports)
    (a : Data) (xs : List Bool) (hs : a.stacks (ports 0) = xs)
    (hz : a.stacks (ports 1) = []) :
    ∃ t b, Eval (liftCommand Tally.command 0 1 tallyRegs ports) t a b ∧
      t ≤ 5*xs.length+3 ∧ b.stacks (ports 0) = [] ∧
      b.stacks (ports 1) = countWord xs ∧
      (∀ i : Fin 7, i ≠ ports 0 → i ≠ ports 1 → b.stacks i = a.stacks i) := by
  let r := a.regs ∘ tallyRegs
  have hstart : projectState tallyRegs ports a = Tally.state r xs [] := by
    apply congrArg₂ State.mk
    · rfl
    · funext i; fin_cases i <;> first | exact hs | exact hz
  obtain ⟨t,q,he,ht⟩ := Tally.command_eval r xs []
  rw [← hstart] at he
  let z := Tally.ready q [] (countWord xs++[])
  let b := embedState tallyRegs ports a z
  have hb := eval_liftCommand_from_state Tally.command 0 1 tallyRegs ports a
    (Fin.castAdd_injective 2 6) hp he
  refine ⟨_,b,hb,by omega,?_,?_,?_⟩
  · exact embedState_stack tallyRegs ports a z hp 0
  · simpa [z,Tally.ready,Tally.state] using embedState_stack tallyRegs ports a z hp 1
  · intro i h0 h1
    apply embedState_stack_frame tallyRegs ports a z i
    rintro ⟨j,hj⟩
    fin_cases j
    · exact h0 hj.symm
    · exact h1 hj.symm

def allowance (e : Equation) : Nat :=
  ProducerFieldLoader.loadCost (fields e)+5*(e.left.length+e.right.length)+
    9*(e.left.length+1)+8

/-- Fixed physical equation kernel. It counts each contribution and
uses the existing bit equality machine to produce a single answer bit. -/
theorem command_eval (e : Equation) (a : Data)
    (hs : a.stacks inputPort = payload e)
    (hz : ∀ i : Fin 7, i ≠ inputPort → a.stacks i = []) :
    ∃ t b, Eval command t a b ∧ t ≤ allowance e ∧ b.stacks outputPort = [holds e] := by
  let fs := fields e
  have hd : ∀ f ∈ fs, f.1 ≠ loader.source ∧ f.1 ≠ loader.payload := by
    intro f hf
    simp [fs,fields] at hf
    rcases hf with rfl | rfl <;> decide
  obtain ⟨c,hc,_,_,hfields,hframe,_⟩ :=
    ProducerFieldLoader.loadFields_eval loader fs a [] (by simpa [payload,fs,fields] using hs)
      (hz 6 (by decide)) (by change ([0,2] : List (Fin 7)).Nodup; decide) hd (fun f hf => hz f.1 (hd f hf).1)
  have h0 : c.stacks 0 = e.left := hfields _ (by simp [fs,fields])
  have h2 : c.stacks 2 = e.right := hfields _ (by simp [fs,fields])
  have h1 : c.stacks 1 = [] :=
    (hframe 1 (by decide) (by decide) (by decide)).trans (hz 1 (by decide))
  have h3 : c.stacks 3 = [] :=
    (hframe 3 (by decide) (by decide) (by decide)).trans (hz 3 (by decide))
  have h4 : c.stacks 4 = [] :=
    (hframe 4 (by decide) (by decide) (by decide)).trans (hz 4 (by decide))
  obtain ⟨t,d,ht,htc,_,hleft,hdf⟩ := tally_eval leftStacks (by decide) c e.left h0 h1
  obtain ⟨u,f,hu,huc,_,hright,hff⟩ := tally_eval rightStacks (by decide) d e.right
    ((hdf 2 (by decide) (by decide)).trans h2) ((hdf 3 (by decide) (by decide)).trans h3)
  have hf1 : f.stacks 1 = countWord e.left :=
    (hff 1 (by decide) (by decide)).trans hleft
  have hf4 : f.stacks 4 = [] :=
    (hff 4 (by decide) (by decide)).trans ((hdf 4 (by decide) (by decide)).trans h4)
  let localState := projectState compareRegs compareStacks f
  obtain ⟨v,hv,z,he,hresult,_,_,hz4,_,_,_,_⟩ := membershipEq_eval localState
  let g := embedState compareRegs compareStacks f z
  have hg := eval_liftCommand_from_state (.call membershipEqProgram) 1 3 compareRegs compareStacks f
    (Fin.castAdd_injective 7 1) (Fin.castAdd_injective 5 2) he
  have hbool : g.regs 4 = holds e := by
    rw [show (4 : Fin 8) = compareRegs 4 from rfl,
      embedState_register compareRegs compareStacks f z (Fin.castAdd_injective 7 1) 4,
      hresult]
    change decide (f.stacks 1 = f.stacks 3) = _
    rw [hf1,hright]
    rfl
  have hg4 : g.stacks 4 = [] :=
    (embedState_stack compareRegs compareStacks f z (Fin.castAdd_injective 5 2) 4).trans
      (hz4.trans hf4)
  let b := (StructuredProgram.Atom.push outputPort (4 : Fin 8)).eval g
  have hb : Eval emit 1 g b := .base (.atom _ _)
  have hword : b.stacks outputPort = [holds e] := by
    simp [b,outputPort,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hbool,hg4]
  have hlen : (countWord e.left).length ≤ e.left.length := by
    simp [countWord,List.length_filter_le]
  change v ≤ 9*((f.stacks 1).length+1) at hv
  rw [hf1] at hv
  refine ⟨_,b,hc.seq (ht.seq (hu.seq (hg.seq hb))),?_,hword⟩
  unfold allowance
  omega

#print axioms Tally.command_eval
#print axioms command_eval
end GIR.Complexity.LocalHintEquation
