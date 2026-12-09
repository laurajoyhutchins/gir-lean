import GIR.Complexity.Machine.SignedAccumulationRuntime
import GIR.Complexity.Machine.ProducerFrameMachine

/-! Consume a reverse-cons list of raw retrieval records, restore original
visit order on the actual right archive, then use the existing signed
unit accumulation command with +1. Duplicate keys are admitted in the
incoming list. The initial accumulator must be sparse (e.g. advice scalar).
No additional arithmetic or insertion implementation. -/
namespace GIR.Complexity.RetrievalCollisionFold
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open SubexpNormalizeProgram (filterState reverseRecordsCmd reverseRecords_eval reverseRecords_budget)

abbrev Data := StructuredProgram.State 75 57
abbrev Code := Cmd 75 57

def accRegs : Fin 72 → Fin 75 := Fin.castAdd 3
def accStacks : Fin 55 → Fin 57 := Fin.castAdd 2
def orderRegs : Fin 3 → Fin 75 := ![72,73,74]
def orderStacks : Fin 4 → Fin 57 := ![55,54,49,56]
theorem accRegs_inj : Function.Injective accRegs := Fin.castAdd_injective 72 3
theorem accStacks_inj : Function.Injective accStacks := Fin.castAdd_injective 55 2
theorem orderRegs_inj : Function.Injective orderRegs := by decide
theorem orderStacks_inj : Function.Injective orderStacks := by decide

def view (a : Data) := projectState accRegs accStacks a
def rowView (a : Data) := SignedAccumulationRuntime.view (view a)
def records (q : Poly) := q.map MeasuredPolynomialFold.encodeTerm

def restoreOrder : Code := liftCommand reverseRecordsCmd 0 2 orderRegs orderStacks
def setPositive : Code := .base (.atom (.set 71 false))
def accumulate : Code := liftCommand SignedAccumulationRuntime.command 46 0 accRegs accStacks
def command : Code := .seq restoreOrder (.seq setPositive accumulate)

theorem restore_eval (a : Data) (q : Poly)
    (h55 : a.stacks 55 = encodeRecords (records q).reverse)
    (h54 : a.stacks 54 = []) (h49 : a.stacks 49 = encodeRecords [])
    (h56 : a.stacks 56 = []) :
    ∃ n b, Eval restoreOrder n a b ∧ n ≤ 10*(encodeRecords (records q)).length+1 ∧
      b.stacks 49 = encodeRecords (records q) ∧ b.stacks 55 = [] ∧ b.stacks 56 = [] ∧
      (∀ i : Fin 55, i ≠ 49 → (view b).stacks i = (view a).stacks i) ∧
      (view b).regs = (view a).regs := by
  let v := a.regs 72
  let p := a.regs 73
  let f := a.regs 74
  have hstart : projectState orderRegs orderStacks a =
      filterState v p f (encodeRecords (records q).reverse) [] (encodeRecords []) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> first | exact h55 | exact h54 | exact h49 | exact h56
  obtain ⟨n,hn,he⟩ := reverseRecords_eval (records q).reverse [] [] [] v p f
  simp only [List.append_nil,List.reverse_reverse] at he
  rw [← hstart] at he
  let z := filterState false true false [] [] (encodeRecords (records q)) []
  let b := embedState orderRegs orderStacks a z
  have hb := eval_liftCommand_from_state reverseRecordsCmd 0 2 orderRegs orderStacks
    a orderRegs_inj orderStacks_inj he
  have hlen := encodeRecords_length (records q)
  rw [reverseRecords_budget] at hn
  simp only [List.map_reverse,List.sum_reverse,List.length_reverse] at hn
  refine ⟨n+1,b,hb,by omega,?_,?_,?_,?_,?_⟩
  · exact embedState_stack orderRegs orderStacks a z orderStacks_inj 2
  · exact embedState_stack orderRegs orderStacks a z orderStacks_inj 0
  · exact embedState_stack orderRegs orderStacks a z orderStacks_inj 3
  · intro i hi
    change b.stacks (accStacks i) = a.stacks (accStacks i)
    by_cases h : i = 54
    · subst i
      exact (embedState_stack orderRegs orderStacks a z orderStacks_inj 1).trans h54.symm
    · apply embedState_stack_frame
      rintro ⟨j,hj⟩
      have hh : (accStacks i).val < 55 := i.isLt
      fin_cases j
      · have h' := congrArg Fin.val hj
        simp [orderStacks,accStacks] at h'
        omega
      · apply h
        exact Fin.ext (congrArg Fin.val hj).symm
      · apply hi
        exact Fin.ext (congrArg Fin.val hj).symm
      · have h' := congrArg Fin.val hj
        simp [orderStacks,accStacks] at h'
        omega
  · funext i
    change b.regs (accRegs i) = a.regs (accRegs i)
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    have hh : (accRegs i).val < 72 := i.isLt
    have hh' : 72 ≤ (orderRegs j).val := by fin_cases j <;> decide
    rw [hj] at hh'
    omega

theorem setPositive_eval (a : Data) :
    ∃ b, Eval setPositive 1 a b ∧ b.stacks = a.stacks ∧
      b.regs 71 = false ∧ (∀ i : Fin 75, i ≠ 71 → b.regs i = a.regs i) := by
  let b := (StructuredProgram.Atom.set (71 : Fin 75) false : StructuredProgram.Atom 75 57).eval a
  refine ⟨b,.base (.atom _ _),rfl,rfl,?_⟩
  intro i hi
  simp [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
    StructuredProgram.State.ofCfg,execInstr,hi]

theorem scaled_one (q : Poly) : MeasuredPolynomialAccumulation.scaled 1 q = q := by
  induction q with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨e,c⟩
    simp [MeasuredPolynomialAccumulation.scaled,ih]

/-- The complete measured collision fold for a preloaded raw record
stream. The source is consumed, and original order is restored before
the existing exact signed accumulation with +1. The output is the exact
sparse list, with cancellations and repeated exponent visits respected. -/
theorem command_eval (W D B : Nat) (p q : Poly) (a : Data)
    (hbase : MeasuredPolynomialProduct.ready [] (rowView a) p)
    (h55 : a.stacks 55 = encodeRecords (records q).reverse)
    (h54 : a.stacks 54 = []) (h56 : a.stacks 56 = [])
    (hw : a.stacks 52 = List.replicate W true) (h53 : a.stacks 53 = [])
    (h65 : a.regs 65 = false) (h66 : a.regs 66 = true) (h67 : a.regs 67 = false)
    (hp : KeysWithin (BoundedKey W D) p) (hn : (keys p).Nodup)
    (hq : KeysWithin (BoundedKey W D) q)
    (hm : coefficientMass p+coefficientMass q ≤ 2^B) :
    ∃ n b next, Eval command n a b ∧
      n ≤ 10*(encodeRecords (records q)).length+3+
        SignedAccumulationRuntime.allowance W D B q.length ∧
      MeasuredPolynomialProduct.ready q next (add p q) ∧
      rowView b = RecordPrograms.state PairReplay.outer next false true false (a.stacks 51) [] ∧
      b.stacks 52 = a.stacks 52 ∧ b.stacks 53 = [] ∧ b.stacks 54 = [] ∧
      b.stacks 55 = [] ∧ b.stacks 56 = [] := by
  have h49 : a.stacks 49 = encodeRecords [] := hbase.2.2.2.2.2.2.1
  obtain ⟨n,c,hc,hn',hc49,hc55,hc56,hcf,hcr⟩ := restore_eval a q h55 h54 h49 h56
  obtain ⟨d,hd,hds,hsgn,hdr⟩ := setPositive_eval c
  have hframe (i : Fin 55) (hi : i ≠ 49) :
      (view d).stacks i = (view a).stacks i := by
    exact (congrFun hds (accStacks i)).trans (hcf i hi)
  have hrow (i : Fin 52) (hi : i ≠ 49) :
      (rowView d).stacks i = (rowView a).stacks i := by
    apply hframe
    intro h; apply hi
    exact Fin.ext (show i.val = 49 from congrArg Fin.val h)
  have hrow49 : (rowView d).stacks 49 = encodeRecords (records q) :=
    (congrFun hds 49).trans hc49
  have hpair : (PairReplay.view (rowView d)).stacks = (PairReplay.view (rowView a)).stacks := by
    funext i
    apply hrow
    intro h
    have hh : (PairReplay.stackMap i).val < 46 := i.isLt
    rw [h] at hh
    omega
  obtain ⟨hpair0,h35,h24,h46,h47,h48,_,h50⟩ := hbase
  have hready : MeasuredPolynomialProduct.ready q (rowView d) p := by
    refine ⟨?_,(hrow 35 (by decide)).trans h35,(hrow 24 (by decide)).trans h24,
      (hrow 46 (by decide)).trans h46,(hrow 47 (by decide)).trans h47,
      (hrow 48 (by decide)).trans h48,hrow49,(hrow 50 (by decide)).trans h50⟩
    unfold MeasuredPairInsertion.ready at hpair0 ⊢
    rw [hpair]
    exact hpair0
  have hreg (i : Fin 72) (hi : i ≠ 71) :
      (view d).regs i = (view a).regs i := by
    have hh : accRegs i ≠ 71 := by
      intro h
      exact hi (accRegs_inj (show accRegs i = accRegs 71 from h))
    exact (hdr (accRegs i) hh).trans (congrFun hcr i)
  obtain ⟨m,e,next,he,hm',hnext,hv,h52,h53',h54'⟩ :=
    SignedAccumulationRuntime.command_eval W D B 1 p q (view d) hready
      (by decide) (by change d.regs 71 = decide ((1 : Int) < 0); simpa using hsgn)
      ((hframe 52 (by decide)).trans hw)
      ((hframe 53 (by decide)).trans h53)
      ((hframe 54 (by decide)).trans h54)
      ((hreg 65 (by decide)).trans h65)
      ((hreg 66 (by decide)).trans h66)
      ((hreg 67 (by decide)).trans h67) hp hn hq hm
  let b := embedState accRegs accStacks d e
  have hb := eval_liftCommand_from_state SignedAccumulationRuntime.command 46 0
    accRegs accStacks d accRegs_inj accStacks_inj he
  have hview : view b = e := projectState_embed accRegs accStacks d e accRegs_inj accStacks_inj
  have htail : (view d).stacks 51 = a.stacks 51 := hframe 51 (by decide)
  have hframe' (i : Fin 57) (hi : 55 ≤ i.val) : b.stacks i = d.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have h : (accStacks j).val < 55 := j.isLt
    rw [hj] at h
    omega
  refine ⟨n+(1+(m+1)),b,next,hc.seq (hd.seq hb),by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [scaled_one] using hnext
  · unfold rowView
    rw [hview,hv,htail]
  · exact (embedState_stack accRegs accStacks d e accStacks_inj 52).trans
      (h52.trans (hframe 52 (by decide)))
  · exact (embedState_stack accRegs accStacks d e accStacks_inj 53).trans h53'
  · exact (embedState_stack accRegs accStacks d e accStacks_inj 54).trans h54'
  · exact (hframe' 55 (by decide)).trans ((congrFun hds 55).trans hc55)
  · exact (hframe' 56 (by decide)).trans ((congrFun hds 56).trans hc56)

#print axioms restore_eval
#print axioms scaled_one
#print axioms command_eval
end GIR.Complexity.RetrievalCollisionFold
