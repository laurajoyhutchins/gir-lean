import GIR.Complexity.Machine.SignedAccumulationRuntime
import GIR.Complexity.Machine.ProducerWorkspaceReset

/-! The physical binary arithmetic boundary for clause and cluster assembly.
Operands are already encoded sparse archives. They are not reserialized
as a new packet: stack 51 supplies the left product operand, stack 49
the right operand, stack 0 the accumulator. The same initialization and
arithmetic routines serve both clause and cluster stages. -/
namespace GIR.Complexity.PolynomialAssembly
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open MeasuredPolynomialFold (encodeTerm)
open SignedAccumulationRuntime (Data Code view rowRegs rowStacks rowRegs_inj rowStacks_inj)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def atom (x : StructuredProgram.Atom 72 55) : Code := .base (.atom x)

/-- Static initialization of empty list-marker stacks, using actual pushes.
The command depends only on the fixed ports, not on any operand. -/
def pushFalse : List (Fin 55) → Code
  | [] => .base .skip
  | i::is => .seq (atom (.push i 68)) (pushFalse is)

theorem pushFalse_eval (ports : List (Fin 55)) (a : Data)
    (hr : a.regs 68 = false) (hnd : ports.Nodup)
    (hclean : ∀ i ∈ ports, a.stacks i = []) :
    ∃ b, Eval (pushFalse ports) ports.length a b ∧
      b.regs = a.regs ∧
      (∀ i, b.stacks i = if i ∈ ports then [false] else a.stacks i) := by
  induction ports generalizing a with
  | nil => exact ⟨a,.base (.skip _),rfl,by simp⟩
  | cons i is ih =>
    obtain ⟨hi,hnd'⟩ := List.nodup_cons.mp hnd
    let c := (StructuredProgram.Atom.push i (68 : Fin 72)).eval a
    have hc : Eval (atom (.push i 68)) 1 a c := .base (.atom _ _)
    have hcs (j : Fin 55) : c.stacks j =
        if j = i then [false] else a.stacks j := by
      by_cases hj : j = i
      · subst j
        simp [c,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg,execInstr,hr,hclean i (by simp)]
      · simp [c,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg,execInstr,hj]
    have hcr : c.regs = a.regs := rfl
    obtain ⟨b,hb,hbr,hbs⟩ := ih c (by rw [hcr,hr]) hnd' (by
      intro j hj
      rw [hcs,if_neg]
      · exact hclean j (List.mem_cons_of_mem _ hj)
      · intro h; subst j; exact hi hj)
    refine ⟨b,?_,hbr.trans hcr,?_⟩
    · simpa [pushFalse,List.length_cons,Nat.add_comm] using hc.seq hb
    · intro j
      rw [hbs,hcs]
      by_cases hj : j = i
      · subst j; simp [hi]
      · simp [hj]

/-- The parser controls are shared by product and signed accumulation. -/
def seedWorkspace (ports : List (Fin 55)) : Code :=
  .seq (ProducerWorkspaceReset.setFalse [65,67,68])
    (.seq (atom (.set 66 true)) (pushFalse ports))

theorem seedWorkspace_eval (ports : List (Fin 55)) (a : Data)
    (hnd : ports.Nodup) (hclean : ∀ i ∈ ports, a.stacks i = []) :
    ∃ b, Eval (seedWorkspace ports) (4+ports.length) a b ∧
      (∀ i, b.stacks i = if i ∈ ports then [false] else a.stacks i) ∧
      b.regs 65 = false ∧ b.regs 66 = true ∧ b.regs 67 = false ∧
      (∀ j : Fin 72, j ≠ 65 → j ≠ 66 → j ≠ 67 → j ≠ 68 →
        b.regs j = a.regs j) := by
  obtain ⟨c,hc,hcs,hcr⟩ :=
    ProducerWorkspaceReset.setFalse_eval ([65,67,68] : List (Fin 72)) a
  let d := (StructuredProgram.Atom.set (66 : Fin 72) true : StructuredProgram.Atom 72 55).eval c
  have hd : Eval (atom (.set 66 true)) 1 c d := .base (.atom _ _)
  have hds : d.stacks = a.stacks := hcs
  have hdr (j : Fin 72) : d.regs j = if j = 66 then true else c.regs j := by
    by_cases h : j = 66 <;> simp [d,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,h]
  have h68 : d.regs 68 = false := by rw [hdr,hcr]; simp
  obtain ⟨b,hb,hbr,hbs⟩ := pushFalse_eval ports d h68 hnd (by
    intro i hi; rw [hds]; exact hclean i hi)
  refine ⟨b,?_,?_,?_,?_,?_,?_⟩
  · have he := hc.seq (hd.seq hb)
    have hcost : ([65,67,68] : List (Fin 72)).length + (1+ports.length) = 4+ports.length := by
      simp only [List.length_cons,List.length_nil]
      omega
    rw [hcost] at he
    exact he
  · intro i; rw [hbs,hds]
  · rw [hbr,hdr,hcr]; simp
  · rw [hbr,hdr]; simp
  · rw [hbr,hdr,hcr]; simp
  · intro j h65 h66 h67 h68
    rw [hbr,hdr,hcr]
    simp [h65,h66,h67,h68]

/-- A single archive-to-arithmetic readiness theorem serves both
operations. Marker and scratch conventions are checked in one place. -/
theorem ready_of_archives (p q : Poly) (a : Data)
    (h0 : a.stacks 0 = encodeRecords (InsertionRecordIterator.records p))
    (h10 : a.stacks 10 = [false]) (h36 : a.stacks 36 = [false])
    (h49 : a.stacks 49 = encodeRecords (q.map encodeTerm))
    (hzero : ∀ i : Fin 55, i ≠ 0 → i ≠ 10 → i ≠ 36 →
      i ≠ 49 → i ≠ 51 → i ≠ 52 → a.stacks i = []) :
    MeasuredPolynomialProduct.ready q (view a) p := by
    refine ⟨⟨h0,h10,?_,h36,?_⟩,
      hzero 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hzero 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hzero 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hzero 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hzero 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h49,hzero 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · intro i hi h0 h10
      fin_cases i <;> simp at hi h0 h10 <;>
        (change a.stacks _ = []; exact hzero _ (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide))
    · intro i hi h24 h35 h36
      fin_cases i <;> simp at hi h24 h35 h36 <;>
        (change a.stacks _ = []; exact hzero _ (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide))


def multiply : Code := .seq (seedWorkspace [0,10,36])
  (liftCommand MeasuredPolynomialProduct.command 51 0 rowRegs rowStacks)

/-- Inputs are already physical archives. The only newly generated
words are fixed one-bit parser and empty-accumulator markers. -/
theorem multiply_eval (H W C D E B : Nat) (p q : Poly) (a : Data)
    (hpword : a.stacks 51 = encodeRecords (p.map encodeTerm))
    (hqword : a.stacks 49 = encodeRecords (q.map encodeTerm))
    (hzero : ∀ i : Fin 55, i ≠ 49 → i ≠ 51 → i ≠ 52 → a.stacks i = [])
    (hp : KeysWithin (BoundedKey W D) p) (hq : KeysWithin (BoundedKey W E) q)
    (hm : coefficientMass p*coefficientMass q ≤ 2^B)
    (hinput : ∀ t ∈ p++q, t.1.length = W ∧
      (∀ x ∈ t.1, x ≤ 2^H) ∧ t.2.natAbs ≤ 2^C) :
    ∃ n b, Eval multiply n a b ∧
      n ≤ 8+MeasuredPolynomialProduct.productAllowance H W C D E B p.length q.length ∧
      b.stacks 0 = encodeRecords (InsertionRecordIterator.records (mul p q)) ∧
      b.stacks 52 = a.stacks 52 := by
  obtain ⟨c,hc,hcs,h65,h66,h67,_⟩ := seedWorkspace_eval [0,10,36] a (by decide) (by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl | rfl <;> exact hzero _ (by decide) (by decide) (by decide))
  have h0 : c.stacks 0 = [false] := by rw [hcs]; simp
  have h10 : c.stacks 10 = [false] := by rw [hcs]; simp
  have h36 : c.stacks 36 = [false] := by rw [hcs]; simp
  have hz (i : Fin 55) (h0 : i ≠ 0) (h10 : i ≠ 10) (h36 : i ≠ 36)
      (h49 : i ≠ 49) (h51 : i ≠ 51) (h52 : i ≠ 52) : c.stacks i = [] := by
    rw [hcs]
    simpa [h0,h10,h36] using hzero i h49 h51 h52
  have h49 : c.stacks 49 = encodeRecords (q.map encodeTerm) := by
    rw [hcs]; simpa using hqword
  have h51 : c.stacks 51 = encodeRecords (p.map encodeTerm) := by
    rw [hcs]; simpa using hpword
  have hready := ready_of_archives [] q c h0 h10 h36 h49 hz
  have hself := RecordPrograms.state_eq_self PairReplay.outer (view c) false true false
    (encodeRecords (p.map encodeTerm)) [] h65 h66 h67 h51
    (hz 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨t,next,ht,_,he,hout⟩ :=
    MeasuredPolynomialProduct.command_eval H W C D E B p q (view c) hready hp hq hm hinput
      false true false
  rw [hself] at he
  let z := RecordPrograms.state PairReplay.outer next false true false [] []
  let b := embedState rowRegs rowStacks c z
  have hb := eval_liftCommand_from_state MeasuredPolynomialProduct.command 51 0
    rowRegs rowStacks c rowRegs_inj rowStacks_inj he
  refine ⟨_,b,hc.seq hb,by simp only [List.length_cons,List.length_nil] ; omega,?_,?_⟩
  · exact (embedState_stack rowRegs rowStacks c z rowStacks_inj 0).trans hout
  · have hframe := embedState_stack_frame rowRegs rowStacks c z 52 (by
      rintro ⟨i,hi⟩
      have h := congrArg (fun x : Fin 55 => x.val) hi
      have hil := i.isLt
      change i.val = 52 at h
      omega)
    exact hframe.trans (by rw [hcs]; rfl)

/-- The signed accumulator is the other assembly operation. Its left
archive is already sparse and canonical; only control stacks are seeded.
Sign is a physical register, not an assumed semantic arithmetic result. -/
def accumulate : Code := .seq (seedWorkspace [10,36]) SignedAccumulationRuntime.command

theorem accumulate_eval (W D B : Nat) (sign : Int) (p q : Poly) (a : Data)
    (hsign : sign.natAbs = 1) (hs : a.regs 71 = decide (sign < 0))
    (hpword : a.stacks 0 = encodeRecords (InsertionRecordIterator.records p))
    (hqword : a.stacks 49 = encodeRecords (q.map encodeTerm))
    (hw : a.stacks 52 = List.replicate W true)
    (hzero : ∀ i : Fin 55, i ≠ 0 → i ≠ 49 → i ≠ 51 → i ≠ 52 → a.stacks i = [])
    (hp : KeysWithin (BoundedKey W D) p) (hn : (keys p).Nodup)
    (hq : KeysWithin (BoundedKey W D) q)
    (hm : coefficientMass p+coefficientMass q ≤ 2^B) :
    ∃ n b, Eval accumulate n a b ∧
      n ≤ 6+SignedAccumulationRuntime.allowance W D B q.length ∧
      b.stacks 0 = encodeRecords (InsertionRecordIterator.records
        (add p (MeasuredPolynomialAccumulation.scaled sign q))) ∧
      b.stacks 52 = a.stacks 52 := by
  obtain ⟨c,hc,hcs,h65,h66,h67,hcr⟩ := seedWorkspace_eval [10,36] a (by decide) (by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> exact hzero _ (by decide) (by decide) (by decide) (by decide))
  have hz (i : Fin 55) (h0 : i ≠ 0) (h10 : i ≠ 10) (h36 : i ≠ 36)
      (h49 : i ≠ 49) (h51 : i ≠ 51) (h52 : i ≠ 52) : c.stacks i = [] := by
    rw [hcs]
    simpa [h10,h36] using hzero i h0 h49 h51 h52
  have h0 : c.stacks 0 = encodeRecords (InsertionRecordIterator.records p) := by
    rw [hcs]; simpa using hpword
  have h10 : c.stacks 10 = [false] := by rw [hcs]; simp
  have h36 : c.stacks 36 = [false] := by rw [hcs]; simp
  have h49 : c.stacks 49 = encodeRecords (q.map encodeTerm) := by
    rw [hcs]; simpa using hqword
  have hready := ready_of_archives p q c h0 h10 h36 h49 hz
  have hc52 : c.stacks 52 = a.stacks 52 := by rw [hcs]; rfl
  obtain ⟨t,b,next,he,ht,hnext,hrow,h52,_,_⟩ :=
    SignedAccumulationRuntime.command_eval W D B sign p q c hready hsign
      ((hcr 71 (by decide) (by decide) (by decide) (by decide)).trans hs)
      (hc52.trans hw)
      (hz 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hz 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      h65 h66 h67 hp hn hq hm
  refine ⟨_,b,hc.seq he,by simp only [List.length_cons,List.length_nil]; omega,?_,h52.trans hc52⟩
  have h := congrArg (fun x : PairReplay.Data => x.stacks 0) hrow
  exact h.trans ((RecordPrograms.state_stack_frame PairReplay.outer next false true false
    (c.stacks 51) [] 0 (by decide) (by decide)).trans hnext.1.1)


/-- The same signed accumulation operation handles local literal
complement, final clause complement, and cluster summation. The unit
initial accumulator, where required, must be physically supplied. -/
theorem scaled_negative (q : Poly) : MeasuredPolynomialAccumulation.scaled (-1) q = neg q := by
  unfold MeasuredPolynomialAccumulation.scaled neg
  apply List.map_congr_left
  intro t _
  rcases t with ⟨e,z⟩
  simp

theorem complement_eval (W D B : Nat) (q : Poly) (a : Data)
    (hs : a.regs 71 = true)
    (hpword : a.stacks 0 = encodeRecords (InsertionRecordIterator.records (scalar W 1)))
    (hqword : a.stacks 49 = encodeRecords (q.map encodeTerm))
    (hw : a.stacks 52 = List.replicate W true)
    (hzero : ∀ i : Fin 55, i ≠ 0 → i ≠ 49 → i ≠ 51 → i ≠ 52 → a.stacks i = [])
    (hq : KeysWithin (BoundedKey W D) q)
    (hm : coefficientMass (scalar W 1)+coefficientMass q ≤ 2^B) :
    ∃ n b, Eval accumulate n a b ∧
      n ≤ 6+SignedAccumulationRuntime.allowance W D B q.length ∧
      b.stacks 0 = encodeRecords (InsertionRecordIterator.records (add (scalar W 1) (neg q))) ∧
      b.stacks 52 = a.stacks 52 := by
  obtain ⟨n,b,he,hn,hout,h52⟩ :=
    accumulate_eval W D B (-1) (scalar W 1) q a (by decide) (by simpa using hs) hpword hqword hw hzero
      (scalar_support W D _) (scalar_keys_nodup W _) hq hm
  rw [scaled_negative] at hout
  exact ⟨n,b,he,hn,hout,h52⟩

#print axioms complement_eval

#print axioms multiply_eval
#print axioms accumulate_eval
end GIR.Complexity.PolynomialAssembly
