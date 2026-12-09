import GIR.Complexity.Machine.AdviceMaskGuard
import GIR.Complexity.Machine.AdviceBucketEnvelope
import GIR.Complexity.Machine.AccumulatorCanonical
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! Physically add one advice-table entry to the signed buckets. The two
masks are loaded words and the advice magnitude/sign are actual machine
data. The guard decides whether to add and flips the sign for odd keys.
The non-admitted path consumes the magnitude too. -/
namespace GIR.Complexity.AdviceContributionMachine
open GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls

abbrev Data := StructuredProgram.State 15 6
abbrev Code := Cmd 15 6

def guardRegs : Fin 7 → Fin 15 := Fin.castAdd 8
def guardStacks : Fin 2 → Fin 6 := ![4,5]
def accRegs : Fin 8 → Fin 15 := Fin.natAdd 7
def accStacks : Fin 4 → Fin 6 := Fin.castAdd 2
theorem guardRegs_inj : Function.Injective guardRegs := Fin.castAdd_injective 7 8
theorem guardStacks_inj : Function.Injective guardStacks := by decide
theorem accRegs_inj : Function.Injective accRegs := Fin.natAdd_injective 8 7
theorem accStacks_inj : Function.Injective accStacks := Fin.castAdd_injective 4 2

def guard : Code := liftCommand (.base AdviceMaskGuard.command) 0 0 guardRegs guardStacks
def flip : Code := .base (.atom (.bxor 14 14 5))
def accumulate : Code := liftCommand GeographicAccumulator.command 2 0 accRegs accStacks
def discard : Code := .call (StackRoutines.clearProgram 2 7 8)
def command : Code := .seq guard (.seq flip (.ite 4 accumulate discard))

def view (a : Data) := projectState accRegs accStacks a
def totals (a : Data) := GeographicAccumulator.totals (view a)

theorem guard_eval (a : Data) (u s : Mask) (hl : u.length = s.length)
    (hu : a.stacks 4 = u) (hs : a.stacks 5 = s) :
    ∃ b, Eval guard (8*u.length+5) a b ∧ b.stacks 4 = [] ∧ b.stacks 5 = [] ∧
      b.regs 4 = subset u s ∧ b.regs 5 = AdviceMaskGuard.odd u ∧ view b = view a := by
  let r := a.regs ∘ guardRegs
  have hstart : projectState guardRegs guardStacks a = AdviceMaskGuard.state r u s := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> first | exact hu | exact hs
  obtain ⟨q,hq,hsub,hodd⟩ := AdviceMaskGuard.command_eval r u s hl
  let z := AdviceMaskGuard.ready q [] []
  let b := embedState guardRegs guardStacks a z
  have he : Eval (.base AdviceMaskGuard.command) (8*u.length+4)
      (projectState guardRegs guardStacks a) z := by
    rw [hstart]; exact .base hq
  have hb := eval_liftCommand_from_state (.base AdviceMaskGuard.command) 0 0
    guardRegs guardStacks a guardRegs_inj guardStacks_inj he
  refine ⟨b,hb,?_,?_,?_,?_,?_⟩
  · exact embedState_stack guardRegs guardStacks a z guardStacks_inj 0
  · exact embedState_stack guardRegs guardStacks a z guardStacks_inj 1
  · exact (embedState_register guardRegs guardStacks a z guardRegs_inj 4).trans hsub
  · exact (embedState_register guardRegs guardStacks a z guardRegs_inj 5).trans hodd
  · apply congrArg₂ StructuredProgram.State.mk
    · funext i
      apply embedState_register_frame
      rintro ⟨j,hj⟩
      have h : (guardRegs j).val < 7 := j.isLt
      have h' : 7 ≤ (accRegs i).val := by simp [accRegs]
      rw [hj] at h
      omega
    · funext i
      apply embedState_stack_frame
      rintro ⟨j,hj⟩
      have h : 4 ≤ (guardStacks j).val := by fin_cases j <;> decide
      have h' : (accStacks i).val < 4 := i.isLt
      rw [hj] at h
      omega

theorem flip_eval (a : Data) :
    ∃ b, Eval flip 1 a b ∧ b.stacks = a.stacks ∧
      b.regs 14 = Bool.xor (a.regs 14) (a.regs 5) ∧ b.regs 4 = a.regs 4 := by
  let b := (StructuredProgram.Atom.bxor (14 : Fin 15) 14 5).eval a
  exact ⟨b,.base (.atom _ _),rfl,rfl,rfl⟩

def cost (a : Data) (W : Nat) :=
  8*W+33*(max (max (a.stacks 0).length (a.stacks 1).length)
    (a.stacks 2).length+1)+40

/-- The actual guarded contribution preserves the exact canonical
representation of both buckets, not just their signed difference. -/
theorem command_canonical (a : Data) (state : SignedTotals) (u s : Mask) (z : Int)
    (hl : u.length = s.length)
    (hu : a.stacks 4 = u) (hs : a.stacks 5 = s)
    (hm : a.stacks 2 = binaryNat z.natAbs) (hsgn : a.regs 14 = decide (z < 0))
    (hc : a.stacks 3 = []) (hrep : AccumulatorExecution.represents (view a) state) :
    ∃ n b, Eval command n a b ∧ n ≤ cost a u.length ∧
      AccumulatorExecution.represents (view b) (AdviceBucketEnvelope.step s state (u,z)) ∧
      b.stacks 2 = [] ∧ b.stacks 3 = [] ∧ b.stacks 4 = [] ∧ b.stacks 5 = [] := by
  obtain ⟨b,hb,hb4,hb5,hsub,hodd,hview⟩ := guard_eval a u s hl hu hs
  obtain ⟨c,hcRun,hcs,hc14,hc4⟩ := flip_eval b
  have hst : (view c).stacks = (view a).stacks := by
    funext i
    exact (congrFun hcs (accStacks i)).trans
      (congrArg (fun z : GeographicAccumulator.Data => z.stacks i) hview)
  have hc3 : (view c).stacks 3 = [] := by rw [hst]; exact hc
  have hc2 : (view c).stacks 2 = binaryNat z.natAbs := by rw [hst]; exact hm
  have hsign : (view c).regs 7 = Bool.xor (decide (z < 0)) (AdviceMaskGuard.odd u) := by
    change c.regs 14 = _
    rw [hc14,hodd]
    congr 1
    exact (congrArg (fun v : GeographicAccumulator.Data => v.regs 7) hview).trans hsgn
  have hflag : c.regs 4 = subset u s := hc4.trans hsub
  have hrep' : AccumulatorExecution.represents (view c) state := by
    unfold AccumulatorExecution.represents at hrep ⊢
    rw [hst]
    exact hrep
  have hc4' : c.stacks 4 = [] := (congrFun hcs 4).trans hb4
  have hc5' : c.stacks 5 = [] := (congrFun hcs 5).trans hb5
  cases h : subset u s with
  | false =>
    let d : Data := ⟨readRegs c.regs 7 8 none,StackRoutines.clearStacks 2 c.stacks⟩
    have he : Eval discard (2*(c.stacks 2).length+3) c d :=
      .call _ (ListRegisterProgram.clear_run 2 7 8 c.regs c.stacks)
    have hf : c.regs 4 = false := hflag.trans h
    have hcost : (c.stacks 2).length = (a.stacks 2).length := by
      exact congrArg List.length (congrFun hst 2)
    refine ⟨_,d,hb.seq (hcRun.seq (.ite_false hf he)),?_,?_,?_,?_,?_,?_⟩
    · unfold cost
      rw [hcost]
      have hx : (a.stacks 2).length ≤ max (max (a.stacks 0).length (a.stacks 1).length)
          (a.stacks 2).length := Nat.le_max_right _ _
      omega
    · have hd0 : (view d).stacks 0 = (view c).stacks 0 :=
        StackRoutines.clearStacks_frame 2 0 c.stacks (by decide)
      have hd1 : (view d).stacks 1 = (view c).stacks 1 :=
        StackRoutines.clearStacks_frame 2 1 c.stacks (by decide)
      simpa [AdviceBucketEnvelope.step,h,AccumulatorExecution.represents,hd0,hd1] using hrep'
    · simp [d,StackRoutines.clearStacks]
    · change (StackRoutines.clearStacks 2 c.stacks) 3 = []
      rw [StackRoutines.clearStacks_frame _ _ _ (by decide)]
      exact hc3
    · exact (StackRoutines.clearStacks_frame 2 4 c.stacks (by decide)).trans hc4'
    · exact (StackRoutines.clearStacks_frame 2 5 c.stacks (by decide)).trans hc5'
  | true =>
    obtain ⟨n,w,hw,hn,ht,h2,h3⟩ :=
      AccumulatorExecution.command_canonical (view c) state z.natAbs hrep' hc2 hc3
    let d := embedState accRegs accStacks c w
    have he := eval_liftCommand_from_state GeographicAccumulator.command 2 0
      accRegs accStacks c accRegs_inj accStacks_inj hw
    have hf : c.regs 4 = true := hflag.trans h
    rw [hst] at hn
    change n ≤ 33*(max (max (a.stacks 0).length (a.stacks 1).length)
      (a.stacks 2).length+1)+32 at hn
    have hv : view d = w := projectState_embed accRegs accStacks c w accRegs_inj accStacks_inj
    refine ⟨_,d,hb.seq (hcRun.seq (.ite_true hf he)),?_,?_,?_,?_,?_,?_⟩
    · unfold cost
      omega
    · rw [hv,AdviceBucketEnvelope.step_push s u state z h]
      rw [hsign] at ht
      exact ht
    · exact (embedState_stack accRegs accStacks c w accStacks_inj 2).trans h2
    · exact (embedState_stack accRegs accStacks c w accStacks_inj 3).trans h3
    · exact (embedState_stack_frame accRegs accStacks c w 4 (by decide)).trans hc4'
    · exact (embedState_stack_frame accRegs accStacks c w 5 (by decide)).trans hc5'

/-- The original signed-value interface also accepts noncanonical input
bucket words. It has the same fixed command and measured cost. -/
theorem command_eval (a : Data) (u s : Mask) (z : Int) (hl : u.length = s.length)
    (hu : a.stacks 4 = u) (hs : a.stacks 5 = s)
    (hm : a.stacks 2 = binaryNat z.natAbs) (hsgn : a.regs 14 = decide (z < 0))
    (hc : a.stacks 3 = []) :
    ∃ n b, Eval command n a b ∧ n ≤ cost a u.length ∧
      (totals b).value = (totals a).value + AdviceConstant.contribution s u z ∧
      b.stacks 2 = [] ∧ b.stacks 3 = [] ∧ b.stacks 4 = [] ∧ b.stacks 5 = [] := by
  obtain ⟨b,hb,hb4,hb5,hsub,hodd,hview⟩ := guard_eval a u s hl hu hs
  obtain ⟨c,hcRun,hcs,hc14,hc4⟩ := flip_eval b
  have hst : (view c).stacks = (view a).stacks := by
    funext i
    exact (congrFun hcs (accStacks i)).trans
      (congrArg (fun z : GeographicAccumulator.Data => z.stacks i) hview)
  have hc3 : (view c).stacks 3 = [] := by rw [hst]; exact hc
  have hc2 : (view c).stacks 2 = binaryNat z.natAbs := by rw [hst]; exact hm
  have hsign : (view c).regs 7 = Bool.xor (decide (z < 0)) (AdviceMaskGuard.odd u) := by
    change c.regs 14 = _
    rw [hc14,hodd]
    congr 1
    exact (congrArg (fun v : GeographicAccumulator.Data => v.regs 7) hview).trans hsgn
  have hflag : c.regs 4 = subset u s := hc4.trans hsub
  have htot : totals c = totals a := by
    unfold totals GeographicAccumulator.totals
    rw [hst]
  have hc4' : c.stacks 4 = [] := (congrFun hcs 4).trans hb4
  have hc5' : c.stacks 5 = [] := (congrFun hcs 5).trans hb5
  cases h : subset u s with
  | false =>
    let d : Data := ⟨readRegs c.regs 7 8 none,StackRoutines.clearStacks 2 c.stacks⟩
    have he : Eval discard (2*(c.stacks 2).length+3) c d :=
      .call _ (ListRegisterProgram.clear_run 2 7 8 c.regs c.stacks)
    have hf : c.regs 4 = false := hflag.trans h
    have hcost : (c.stacks 2).length = (a.stacks 2).length := by
      exact congrArg List.length (congrFun hst 2)
    refine ⟨_,d,hb.seq (hcRun.seq (.ite_false hf he)),?_,?_,?_,?_,?_,?_⟩
    · unfold cost
      rw [hcost]
      have hx : (a.stacks 2).length ≤ max (max (a.stacks 0).length (a.stacks 1).length)
          (a.stacks 2).length := Nat.le_max_right _ _
      omega
    · have hd0 : (view d).stacks 0 = (view c).stacks 0 :=
        StackRoutines.clearStacks_frame 2 0 c.stacks (by decide)
      have hd1 : (view d).stacks 1 = (view c).stacks 1 :=
        StackRoutines.clearStacks_frame 2 1 c.stacks (by decide)
      have hh : totals d = totals c := by
        unfold totals GeographicAccumulator.totals
        rw [hd0,hd1]
      rw [hh,htot]
      simp [AdviceConstant.contribution,h]
    · simp [d,StackRoutines.clearStacks]
    · change (StackRoutines.clearStacks 2 c.stacks) 3 = []
      rw [StackRoutines.clearStacks_frame _ _ _ (by decide)]
      exact hc3
    · exact (StackRoutines.clearStacks_frame 2 4 c.stacks (by decide)).trans hc4'
    · exact (StackRoutines.clearStacks_frame 2 5 c.stacks (by decide)).trans hc5'
  | true =>
    obtain ⟨n,w,hw,hn,ht,h2,h3⟩ := GeographicAccumulator.command_eval (view c) hc3
    let d := embedState accRegs accStacks c w
    have he := eval_liftCommand_from_state GeographicAccumulator.command 2 0
      accRegs accStacks c accRegs_inj accStacks_inj hw
    have hf : c.regs 4 = true := hflag.trans h
    rw [hst] at hn
    change n ≤ 33*(max (max (a.stacks 0).length (a.stacks 1).length)
      (a.stacks 2).length+1)+32 at hn
    have hv : totals d = GeographicAccumulator.totals w := by
      unfold totals view
      rw [projectState_embed accRegs accStacks c w accRegs_inj accStacks_inj]
    refine ⟨_,d,hb.seq (hcRun.seq (.ite_true hf he)),?_,?_,?_,?_,?_,?_⟩
    · unfold cost
      omega
    · rw [hv,ht,hsign,hc2,GeographicAccumulator.binaryNat_value]
      change ((totals c).push (Bool.xor (decide (z < 0)) (decide (weight u % 2 ≠ 0))) z.natAbs).value = _
      rw [← AdviceBucketEnvelope.step_push s u (totals c) z h,
        AdviceBucketEnvelope.step_eq,SignedTotals.addInt_value,htot]
    · exact (embedState_stack accRegs accStacks c w accStacks_inj 2).trans h2
    · exact (embedState_stack accRegs accStacks c w accStacks_inj 3).trans h3
    · exact (embedState_stack_frame accRegs accStacks c w 4 (by decide)).trans hc4'
    · exact (embedState_stack_frame accRegs accStacks c w 5 (by decide)).trans hc5'

/-- Admission by a single coefficient-mass bound controls actual
canonical input widths and the physical callback cost. -/
theorem bounded_command_eval (a : Data) (state : SignedTotals) (u s : Mask) (z : Int)
    (B : Nat) (hl : u.length = s.length)
    (hu : a.stacks 4 = u) (hs : a.stacks 5 = s)
    (hm : a.stacks 2 = binaryNat z.natAbs) (hsgn : a.regs 14 = decide (z < 0))
    (hc : a.stacks 3 = []) (hrep : AccumulatorExecution.represents (view a) state)
    (hb : state.positive + state.negative ≤ 2^B) (hz : z.natAbs ≤ 2^B) :
    ∃ n b, Eval command n a b ∧ n ≤ 8*u.length+33*B+106 ∧
      AccumulatorExecution.represents (view b) (AdviceBucketEnvelope.step s state (u,z)) ∧
      b.stacks 2 = [] ∧ b.stacks 3 = [] ∧ b.stacks 4 = [] ∧ b.stacks 5 = [] := by
  obtain ⟨n,b,he,hn,hout,h2,h3,h4,h5⟩ := command_canonical a state u s z hl hu hs hm hsgn hc hrep
  obtain ⟨hp,hq⟩ := hrep
  change a.stacks 0 = binaryNat state.positive at hp
  change a.stacks 1 = binaryNat state.negative at hq
  have hpl : (a.stacks 0).length ≤ B+1 := by rw [hp]; apply binaryNat_length_le; omega
  have hql : (a.stacks 1).length ≤ B+1 := by rw [hq]; apply binaryNat_length_le; omega
  have hml : (a.stacks 2).length ≤ B+1 := by rw [hm]; exact binaryNat_length_le hz
  have hmax : max (max (a.stacks 0).length (a.stacks 1).length) (a.stacks 2).length ≤ B+1 := by omega
  unfold cost at hn
  exact ⟨n,b,he,by omega,hout,h2,h3,h4,h5⟩

#print axioms guard_eval
#print axioms flip_eval
#print axioms command_eval
#print axioms command_canonical
#print axioms bounded_command_eval
end GIR.Complexity.AdviceContributionMachine
