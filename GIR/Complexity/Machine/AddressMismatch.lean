import GIR.Complexity.Machine.InsertionKeyMachine
import GIR.Complexity.Machine.PhysicalRetrievalFactor

/-! A paired address-coordinate comparison. Addresses use the same
canonical binary record format as exponent keys. Each actual frame reader
consumes one coordinate; the existing equality callback compares the
reversed canonical payloads, and a final push appends the mismatch to the
reverse cursor. No host comparison or semantic decoding instruction. -/
namespace GIR.Complexity.AddressMismatch
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open GIR.Algebra

abbrev Data := StructuredProgram.State 8 7
abbrev Code := Cmd 8 7

def regs : Fin 7 → Fin 8 := Fin.castAdd 1
def stacks : Fin 5 → Fin 7 := Fin.castAdd 2
theorem regs_inj : Function.Injective regs := Fin.castAdd_injective 7 1
theorem stacks_inj : Function.Injective stacks := Fin.castAdd_injective 5 2

def left : RecordPrograms.Ports 8 7 where
  tag := 5
  present := 6
  found := 7
  source := 5
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def right : RecordPrograms.Ports 8 7 := { left with
  source := 6
  payload := 2
  source_ne_payload := by decide }

def atom (a : StructuredProgram.Atom 8 7) : Code := .base (.atom a)
def readLeft : Code := .seq (atom (.pop 5 5 6)) (RecordPrograms.reader left)
def readRight : Code := .seq (atom (.pop 6 5 6)) (RecordPrograms.reader right)
def compare : Code := liftCommand ExecCNFMembership.callback 1 4 regs stacks
def clearQuery : Code := .call (StackRoutines.clearProgram 2 0 1)
def emit : Code := .seq (atom (.bnot 4 4)) (atom (.push 0 4))
def pair : Code := .seq readLeft (.seq readRight (.seq compare (.seq clearQuery emit)))

def ready (a : Data) (xs ys : List Nat) (acc : List Bool) : Prop :=
  a.stacks 5 = InsertionKeyMachine.keyPayload xs ∧
  a.stacks 6 = InsertionKeyMachine.keyPayload ys ∧
  a.stacks 0 = acc ∧
  (∀ i : Fin 7, 0 < i.val → i.val < 5 → a.stacks i = [])

theorem binaryNat_injective (a b : Nat) : binaryNat a = binaryNat b ↔ a = b := by
  constructor
  · intro h
    have hv := congrArg BinaryArithmetic.toNat h
    simpa only [BatchRecordModel.binaryNat_toNat] using hv
  · intro h; rw [h]

theorem reverse_binaryNat_eq (a b : Nat) :
    (binaryNat a).reverse = (binaryNat b).reverse ↔ a = b := by
  constructor
  · intro h
    apply (binaryNat_injective a b).mp
    simpa only [List.reverse_reverse] using congrArg List.reverse h
  · intro h; rw [h]

/-- Read one complete list item, preserving all non-reader ports. -/
theorem readOne (p : RecordPrograms.Ports 8 7) (a : Data) (bits tail : List Bool)
    (hs : a.stacks p.source = true::(Encoding.frame bits ++ tail))
    (hp : a.stacks p.payload = []) :
    ∃ b, Eval (.seq (atom (.pop p.source p.tag p.present)) (RecordPrograms.reader p))
      (6*bits.length+5) a b ∧ b.stacks p.source = tail ∧
      b.stacks p.payload = bits.reverse ∧
      (∀ i : Fin 7, i ≠ p.source → i ≠ p.payload → b.stacks i = a.stacks i) := by
  let v := a.regs p.tag
  let pr := a.regs p.present
  let f := a.regs p.found
  have hself := RecordPrograms.state_eq_self p a v pr f
    (true::(Encoding.frame bits ++ tail)) [] rfl rfl rfl hs hp
  have hpop := RecordPrograms.pop_eval p a v pr f true (Encoding.frame bits++tail) []
  rw [hself] at hpop
  have hread := RecordPrograms.reader_eval p a bits tail [] true true f
  rw [List.append_nil] at hread
  let b := RecordPrograms.state p a false true f tail bits.reverse
  have he : Eval (.seq (atom (.pop p.source p.tag p.present)) (RecordPrograms.reader p))
      (1+(6*bits.length+4)) a b := hpop.seq hread
  refine ⟨b,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he,?_,?_,?_⟩
  · exact RecordPrograms.state_source p a _ _ _ _ _
  · exact RecordPrograms.state_payload p a _ _ _ _ _
  · intro i hi hj
    exact RecordPrograms.state_stack_frame p a _ _ _ _ _ i hi hj

theorem emit_eval (a : Data) :
    ∃ b, Eval emit 2 a b ∧ b.stacks 0 = (!a.regs 4)::a.stacks 0 ∧
      (∀ i : Fin 7, i ≠ 0 → b.stacks i = a.stacks i) := by
  let d := (StructuredProgram.Atom.bnot (4 : Fin 8) 4).eval a
  let b := (StructuredProgram.Atom.push (0 : Fin 7) (4 : Fin 8)).eval d
  refine ⟨b,(Eval.base (StructuredProgram.Eval.atom _ a)).seq
    (Eval.base (StructuredProgram.Eval.atom _ d)),?_,?_⟩
  · simp [b,d,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr]
  · intro i hi
    simp [b,d,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hi]

theorem compare_frame (a : Data) (b : ExecCNFMembership.Data) (i : Fin 7)
    (hi : 5 ≤ i.val) : (embedState regs stacks a b).stacks i = a.stacks i := by
  apply embedState_stack_frame
  rintro ⟨j,hj⟩
  have h : (stacks j).val < 5 := j.isLt
  rw [hj] at h
  omega

theorem pair_eval (a : Data) (x y : Nat) (xs ys : List Nat) (acc : List Bool)
    (ha : ready a (x::xs) (y::ys) acc) :
    ∃ n b, Eval pair n a b ∧
      n ≤ 30*((binaryNat x).length+(binaryNat y).length+1)+20 ∧
      ready b xs ys (decide (x ≠ y)::acc) := by
  obtain ⟨h5,h6,h0,hclean⟩ := ha
  have h5' : a.stacks left.source =
      true::(Encoding.frame (binaryNat x)++InsertionKeyMachine.keyPayload xs) := h5
  obtain ⟨b,hb,hb5,hb1,hbf⟩ := readOne left a (binaryNat x)
    (InsertionKeyMachine.keyPayload xs) h5' (hclean 1 (by decide) (by decide))
  have h6' : b.stacks right.source =
      true::(Encoding.frame (binaryNat y)++InsertionKeyMachine.keyPayload ys) :=
    (hbf 6 (by decide) (by decide)).trans h6
  obtain ⟨c,hc,hc6,hc2,hcf⟩ := readOne right b (binaryNat y)
    (InsertionKeyMachine.keyPayload ys) h6'
    ((hbf 2 (by decide) (by decide)).trans (hclean 2 (by decide) (by decide)))
  let z := projectState regs stacks c
  have hz1 : z.stacks 1 = (binaryNat x).reverse :=
    (hcf 1 (by decide) (by decide)).trans hb1
  have hz2 : z.stacks 2 = (binaryNat y).reverse := hc2
  have hz3 : z.stacks 3 = [] :=
    (hcf 3 (by decide) (by decide)).trans
      ((hbf 3 (by decide) (by decide)).trans (hclean 3 (by decide) (by decide)))
  have hz4 : z.stacks 4 = [] :=
    (hcf 4 (by decide) (by decide)).trans
      ((hbf 4 (by decide) (by decide)).trans (hclean 4 (by decide) (by decide)))
  obtain ⟨n,hn,w,hw,hanswer,hw0,hw1,hw2,hw3,hw4,_,_⟩ :=
    ExecCNFMembership.callback_eval z hz3 hz4
  rw [hz1,hz2,List.length_reverse,List.length_reverse] at hn
  rw [hz1,hz2] at hanswer
  have heq : w.regs 4 = decide (x = y) := by
    simp only [reverse_binaryNat_eq] at hanswer
    exact hanswer
  let d := embedState regs stacks c w
  have hd := eval_liftCommand_from_state ExecCNFMembership.callback 1 4
    regs stacks c regs_inj stacks_inj hw
  have hd2 : d.stacks 2 = (binaryNat y).reverse :=
    (embedState_stack regs stacks c w stacks_inj 2).trans (hw2.trans hz2)
  let e : Data := ⟨readRegs d.regs 0 1 none,StackRoutines.clearStacks 2 d.stacks⟩
  have hclear : Eval clearQuery (2*(binaryNat y).length+3) d e := by
    have h := ListRegisterProgram.clear_run (2 : Fin 7) (0 : Fin 8) 1 d.regs d.stacks
    rw [hd2,List.length_reverse] at h
    exact .call _ h
  have he4 : e.regs 4 = decide (x = y) := by
    change d.regs 4 = _
    exact (embedState_register regs stacks c w regs_inj 4).trans heq
  obtain ⟨f,hf,hf0,hff⟩ := emit_eval e
  have h0' : d.stacks 0 = acc :=
    (embedState_stack regs stacks c w stacks_inj 0).trans
      (hw0.trans ((hcf 0 (by decide) (by decide)).trans
        ((hbf 0 (by decide) (by decide)).trans h0)))
  have hcost : (6*(binaryNat x).length+5)+
      ((6*(binaryNat y).length+5)+((n+1)+((2*(binaryNat y).length+3)+2))) ≤
      30*((binaryNat x).length+(binaryNat y).length+1)+20 := by omega
  refine ⟨_,f,hb.seq (hc.seq (hd.seq (hclear.seq hf))),hcost,?_,?_,?_,?_⟩
  · rw [hff 5 (by decide)]
    change (StackRoutines.clearStacks 2 d.stacks) 5 = _
    simp only [StackRoutines.clearStacks,Function.update_apply,show (5:Fin 7) ≠ 2 by decide,if_false]
    exact (compare_frame c w 5 (by decide)).trans
      ((hcf 5 (by decide) (by decide)).trans hb5)
  · rw [hff 6 (by decide)]
    change (StackRoutines.clearStacks 2 d.stacks) 6 = _
    simp only [StackRoutines.clearStacks,Function.update_apply,show (6:Fin 7) ≠ 2 by decide,if_false]
    exact (compare_frame c w 6 (by decide)).trans hc6
  · rw [hf0,he4]
    have hn : !decide (x = y) = decide (x ≠ y) := by
      by_cases h : x = y <;> simp [h]
    rw [hn]
    change decide (x ≠ y)::(StackRoutines.clearStacks 2 d.stacks) 0 = _
    simp [StackRoutines.clearStacks,h0']
  · intro i hi hj
    have hne : i ≠ 0 := by intro h; subst i; simp at hi
    rw [hff i hne]
    change (StackRoutines.clearStacks 2 d.stacks) i = []
    have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hcases with rfl|rfl|rfl|rfl
    · simpa [StackRoutines.clearStacks] using
        (embedState_stack regs stacks c w stacks_inj 1).trans hw1
    · simp [StackRoutines.clearStacks]
    · simpa [StackRoutines.clearStacks] using
        (embedState_stack regs stacks c w stacks_inj 3).trans hw3
    · simpa [StackRoutines.clearStacks] using
        (embedState_stack regs stacks c w stacks_inj 4).trans hw4

#print axioms readOne
#print axioms pair_eval
end GIR.Complexity.AddressMismatch
