import GIR.Algebra.CanonicalPolynomial
import GIR.Complexity.Machine.PolynomialAssembly
import GIR.Complexity.Machine.RetrievalFactorProducer

/-! Runtime affine clause/literal finalization. The constant is zero or
one according to the physical register 70. Register 71 specifies the
sign of the input polynomial. The scalar is constructed from the
width archive using the existing sparse scalar emitter, then the same
signed accumulation command handles all cases. -/
namespace GIR.Complexity.PolynomialAssembly
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open MeasuredPolynomialFold (encodeTerm)
open SignedAccumulationRuntime (Data Code)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def seedRegs : Fin 5 → Fin 72 := ![62,63,64,65,66]
def seedStacks : Fin 6 → Fin 55 := ![53,47,46,48,54,0]
theorem seedRegs_inj : Function.Injective seedRegs := by decide
theorem seedStacks_inj : Function.Injective seedStacks := by decide

def constantBit (b : Bool) : Int := if b then 1 else 0

def seedHeader : Code :=
  .seq (atom (.set 64 false))
    (.seq (atom (.push 46 70)) (atom (.push 0 64)))

def seedSignedConstant : Code :=
  .seq SignedAccumulationRuntime.copyWidth
    (.seq seedHeader (liftCommand SparseScalarRecord.command 0 5 seedRegs seedStacks))

def signedBit (b negative : Bool) : Int :=
  if b then (if negative then -1 else 1) else 0

def signedConstantAllowance (W : Nat) (b negative : Bool) : Nat :=
  7*W+5+3+1+10*W+8*(binaryNat (signedBit b negative).natAbs).length+
    8*(ScalarTermFrame.payload W (signedBit b negative)).length+38

def seedConstant : Code := .seq (atom (.set 65 false)) seedSignedConstant
def constantAllowance (W : Nat) (b : Bool) : Nat := 1+signedConstantAllowance W b false

/-- No serialized scalar polynomial is assumed at the affine boundary.
Only its one-bit value and the original width archive are inputs. -/
theorem seedSignedConstant_eval (W : Nat) (flag negative : Bool) (a : Data)
    (hw : a.stacks 52 = List.replicate W true) (hb : a.regs 70 = flag)
    (hnegative : a.regs 65 = decide (signedBit flag negative < 0))
    (hz : ∀ i : Fin 55, i ≠ 49 → i ≠ 52 → a.stacks i = []) :
    ∃ n b, Eval seedSignedConstant n a b ∧ n ≤ signedConstantAllowance W flag negative ∧
      b.stacks 0 = encodeRecords (InsertionRecordIterator.records (scalar W (signedBit flag negative))) ∧
      b.stacks 49 = a.stacks 49 ∧ b.stacks 52 = a.stacks 52 ∧
      b.regs 71 = a.regs 71 ∧
      (∀ i : Fin 55, i ≠ 0 → i ≠ 49 → i ≠ 52 → b.stacks i = []) := by
  obtain ⟨c,hc,hcs,hcr⟩ := SignedAccumulationRuntime.copyWidth_eval a
    (hz 53 (by decide) (by decide)) (hz 54 (by decide) (by decide))
  have hc53 : c.stacks 53 = List.replicate W true := by rw [hcs]; simp [hw]
  have hcf (i : Fin 55) (hi : i ≠ 53) : c.stacks i = a.stacks i := by
    rw [hcs]; simp [hi]
  have hc70 : c.regs 70 = flag := by
    rw [hcr]
    exact (StackRoutines.readRegs_frame a.regs 68 69 70 none (by decide) (by decide)).trans hb
  have hc71 : c.regs 71 = a.regs 71 := by
    rw [hcr]
    exact StackRoutines.readRegs_frame a.regs 68 69 71 none (by decide) (by decide)
  let u := (StructuredProgram.Atom.set (64 : Fin 72) false : StructuredProgram.Atom 72 55).eval c
  let v := (StructuredProgram.Atom.push (46 : Fin 55) (70 : Fin 72)).eval u
  let d := (StructuredProgram.Atom.push (0 : Fin 55) (64 : Fin 72)).eval v
  have hd : Eval seedHeader 3 c d :=
    (Eval.base (.atom _ _)).seq ((Eval.base (.atom _ _)).seq (Eval.base (.atom _ _)))
  have hstack (i : Fin 55) : d.stacks i =
      if i = 0 then [false] else if i = 46 then [flag] else c.stacks i := by
    have h0 := hcf 0 (by decide)
    rw [hz 0 (by decide) (by decide)] at h0
    have h46 := hcf 46 (by decide)
    rw [hz 46 (by decide) (by decide)] at h46
    by_cases h : i = 0 <;> by_cases h' : i = 46 <;>
      simp_all [d,v,u,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr]
  have h65 : d.regs 65 = decide (signedBit flag negative < 0) := by
    change c.regs 65 = _
    rw [hcr]
    exact (StackRoutines.readRegs_frame a.regs 68 69 65 none (by decide) (by decide)).trans hnegative
  have h71 : d.regs 71 = a.regs 71 := hc71
  let r := (projectState seedRegs seedStacks d).regs
  have hstart : projectState seedRegs seedStacks d =
      SparseScalarRecord.state r (List.replicate W true) []
        (binaryNat (signedBit flag negative).natAbs) [] [] (encodeRecords []) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      change d.stacks (seedStacks i) = _
      rw [hstack]
      fin_cases i <;>
        simp [seedStacks,SparseScalarRecord.state,hc53,hcf,signedBit] <;>
        first | rfl | exact hz _ (by decide) (by decide) |
          (cases flag <;> cases negative <;> decide)
  have hsign : r 3 = decide (signedBit flag negative < 0) := by
    change d.regs 65 = _
    exact h65
  obtain ⟨r',t,he,ht⟩ := SparseScalarRecord.command_eval W (signedBit flag negative) r [] [] hsign
  rw [← hstart] at he
  let z := SparseScalarRecord.state r' [] [] [] [] []
    (encodeRecords (SparseScalarRecord.append W (signedBit flag negative) []))
  let b := embedState seedRegs seedStacks d z
  have he' := eval_liftCommand_from_state SparseScalarRecord.command 0 5
    seedRegs seedStacks d seedRegs_inj seedStacks_inj he
  have hframe (i : Fin 55) (hi : i ∉ [53,47,46,48,54,0]) : b.stacks i = d.stacks i := by
    apply embedState_stack_frame seedRegs seedStacks d z i
    rintro ⟨j,hj⟩
    apply hi
    rw [← hj]
    fin_cases j <;> decide
  have hf49 : b.stacks 49 = a.stacks 49 := by
    rw [hframe 49 (by decide),hstack]
    simpa using hcf 49 (by decide)
  have hf52 : b.stacks 52 = a.stacks 52 := by
    rw [hframe 52 (by decide),hstack]
    simpa using hcf 52 (by decide)
  have hf71 : b.regs 71 = a.regs 71 := by
    exact (embedState_register_frame seedRegs seedStacks d z 71 (by decide)).trans h71
  have hzero (i : Fin 55) (h0 : i ≠ 0) (h49 : i ≠ 49) (h52 : i ≠ 52) :
      b.stacks i = [] := by
    by_cases hi : i ∈ [53,47,46,48,54,0]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | h
      · exact embedState_stack seedRegs seedStacks d z seedStacks_inj 0
      · exact embedState_stack seedRegs seedStacks d z seedStacks_inj 1
      · exact embedState_stack seedRegs seedStacks d z seedStacks_inj 2
      · exact embedState_stack seedRegs seedStacks d z seedStacks_inj 3
      · exact embedState_stack seedRegs seedStacks d z seedStacks_inj 4
      · exact (h0 h).elim
    · have h46 : i ≠ 46 := by intro h; subst i; exact hi (by decide)
      have h53 : i ≠ 53 := by intro h; subst i; exact hi (by decide)
      rw [hframe i hi,hstack,if_neg h0,if_neg h46,hcf i h53]
      exact hz i h49 h52
  refine ⟨_,b,hc.seq (hd.seq he'),?_,?_,hf49,hf52,hf71,hzero⟩
  · unfold signedConstantAllowance
    simp only [hw,List.length_replicate]
    omega
  · rw [← RetrievalFactorProducer.scalar_records]
    exact embedState_stack seedRegs seedStacks d z seedStacks_inj 5

theorem seedConstant_eval (W : Nat) (flag : Bool) (a : Data)
    (hw : a.stacks 52 = List.replicate W true) (hb : a.regs 70 = flag)
    (hz : ∀ i : Fin 55, i ≠ 49 → i ≠ 52 → a.stacks i = []) :
    ∃ n b, Eval seedConstant n a b ∧ n ≤ constantAllowance W flag ∧
      b.stacks 0 = encodeRecords (InsertionRecordIterator.records (scalar W (constantBit flag))) ∧
      b.stacks 49 = a.stacks 49 ∧ b.stacks 52 = a.stacks 52 ∧
      b.regs 71 = a.regs 71 ∧
      (∀ i : Fin 55, i ≠ 0 → i ≠ 49 → i ≠ 52 → b.stacks i = []) := by
  let c : Data := ⟨Function.update a.regs 65 false,a.stacks⟩
  have hc : Eval (atom (.set 65 false)) 1 a c := .base (.atom _ _)
  have hsgn : c.regs 65 = decide (signedBit flag false < 0) := by
    change Function.update a.regs 65 false 65 = _
    cases flag <;> simp [signedBit]
  have hb' : c.regs 70 = flag := by
    change Function.update a.regs 65 false 70 = _
    simpa using hb
  obtain ⟨n,b,he,hn,h0,h49,h52,h71,hclean⟩ :=
    seedSignedConstant_eval W flag false c hw hb' hsgn hz
  have hconst : signedBit flag false = constantBit flag := by cases flag <;> rfl
  rw [hconst] at h0
  refine ⟨1+n,b,hc.seq he,by unfold constantAllowance; omega,h0,h49,h52,?_,hclean⟩
  simpa [c] using h71

def affine : Code := .seq seedConstant accumulate

/-- A single physical operation covers c+q and c-q. In particular,
constant=1/sign=-1 gives literal or clause complementation.
The constant's seed cost is explicit. -/
theorem affine_eval (W D B : Nat) (flag : Bool) (sign : Int) (q : Poly) (a : Data)
    (hw : a.stacks 52 = List.replicate W true)
    (hc : a.regs 70 = flag) (hs : a.regs 71 = decide (sign < 0))
    (hsign : sign.natAbs = 1)
    (hqword : a.stacks 49 = encodeRecords (q.map encodeTerm))
    (hzero : ∀ i : Fin 55, i ≠ 49 → i ≠ 52 → a.stacks i = [])
    (hq : KeysWithin (BoundedKey W D) q)
    (hm : coefficientMass (scalar W (constantBit flag))+coefficientMass q ≤ 2^B) :
    ∃ n b, Eval affine n a b ∧
      n ≤ constantAllowance W flag+6+SignedAccumulationRuntime.allowance W D B q.length ∧
      b.stacks 0 = encodeRecords (InsertionRecordIterator.records
        (add (scalar W (constantBit flag)) (MeasuredPolynomialAccumulation.scaled sign q))) ∧
      b.stacks 52 = a.stacks 52 := by
  obtain ⟨t,c,he,ht,h0,h49,h52,h71,hz⟩ := seedConstant_eval W flag a hw hc hzero
  obtain ⟨u,b,hu,hub,hout,hwidth⟩ :=
    accumulate_eval W D B sign (scalar W (constantBit flag)) q c hsign
      (h71.trans hs) h0 (h49.trans hqword) (h52.trans hw)
      (fun i h0 h49 _ h52 => hz i h0 h49 h52)
      (scalar_support W D _) (scalar_keys_nodup W _) hq hm
  exact ⟨t+u,b,he.seq hu,by omega,hout,hwidth.trans h52⟩


/-- The exact scheme clause output, retaining original factor order. -/
def clauseValue (W : Nat) (selected : Bool) (factors : List Poly) : Poly :=
  let p := neg (product W factors)
  if selected then p else add (scalar W 1) p

theorem clause_affine_value (W : Nat) (selected : Bool) (factors : List Poly) :
    add (scalar W (constantBit (!selected)))
      (MeasuredPolynomialAccumulation.scaled (-1) (product W factors)) =
      clauseValue W selected factors := by
  rw [scaled_negative]
  cases selected
  · rfl
  · change add (scalar W 0) (neg (product W factors)) = neg (product W factors)
    rw [show scalar W 0 = [] by simp [scalar,insertTerm]]
    exact add_empty_neg_product W factors

/-- The fixed affine command realizes both clause signs. Selection is a
physical register; the negative-only branch is exact as a sparse list,
not just extensionally equal as a polynomial. -/
theorem clauseFinalize_eval (W D B : Nat) (selected : Bool) (factors : List Poly)
    (a : Data)
    (hw : a.stacks 52 = List.replicate W true)
    (hc : a.regs 70 = !selected) (hs : a.regs 71 = true)
    (hqword : a.stacks 49 = encodeRecords ((product W factors).map encodeTerm))
    (hzero : ∀ i : Fin 55, i ≠ 49 → i ≠ 52 → a.stacks i = [])
    (hq : KeysWithin (BoundedKey W D) (product W factors))
    (hm : coefficientMass (scalar W (constantBit (!selected)))+
      coefficientMass (product W factors) ≤ 2^B) :
    ∃ n b, Eval affine n a b ∧
      n ≤ constantAllowance W (!selected)+6+
        SignedAccumulationRuntime.allowance W D B (product W factors).length ∧
      b.stacks 0 = encodeRecords (InsertionRecordIterator.records (clauseValue W selected factors)) ∧
      b.stacks 52 = a.stacks 52 := by
  obtain ⟨n,b,he,hn,hout,hwidth⟩ :=
    affine_eval W D B (!selected) (-1) (product W factors) a hw hc
      (by simpa using hs) (by decide) hqword hzero hq hm
  rw [clause_affine_value] at hout
  exact ⟨n,b,he,hn,hout,hwidth⟩

#print axioms clauseFinalize_eval

#print axioms seedSignedConstant_eval
#print axioms seedConstant_eval
#print axioms affine_eval
end GIR.Complexity.PolynomialAssembly
