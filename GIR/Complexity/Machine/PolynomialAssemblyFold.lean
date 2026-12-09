import GIR.Complexity.Machine.PolynomialAssembly
import GIR.Complexity.Machine.ArchiveTransfer
import GIR.Complexity.Machine.RetrievalCollisionFold
import GIR.Complexity.Machine.RetrievalCandidateWorkspace

/-! Ordered physical polynomial folds. A single iterator serves clause
products, cluster products and cluster sums. The operand stream is
forward ordered; producers with reverse collectors must restore order
before invoking it. The accumulator remains on stack zero across visits.
The scratch cleanup is charged to the local arithmetic execution. -/
namespace GIR.Complexity.PolynomialAssembly
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open MeasuredPolynomialFold (encodeTerm)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Fold
abbrev Data := StructuredProgram.State 77 58
abbrev Code := Cmd 77 58

def regs : Fin 72 → Fin 77 := Fin.castAdd 5
def stacks : Fin 55 → Fin 58 := Fin.castAdd 3
theorem regs_inj : Function.Injective regs := Fin.castAdd_injective 72 5
theorem stacks_inj : Function.Injective stacks := Fin.castAdd_injective 55 3

def outer : RecordPrograms.Ports 77 58 where
  tag := 74
  present := 75
  found := 76
  source := 55
  payload := 56
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def word (p : Poly) : List Bool := encodeRecords (p.map encodeTerm)

def scratchPorts : List (Fin 58) :=
  ((List.finRange 55).filter (fun i => i != 0 && i != 52)).map stacks

theorem scratch_mem (i : Fin 58) :
    i ∈ scratchPorts ↔ i.val < 55 ∧ i ≠ 0 ∧ i ≠ 52 := by
  unfold scratchPorts
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hj
    exact ⟨j.isLt,fun h => hj.2.1 (stacks_inj h),
      fun h => hj.2.2 (stacks_inj h)⟩
  · rintro ⟨hi,h0,h52⟩
    let j : Fin 55 := ⟨i.val,hi⟩
    have he : stacks j = i := Fin.ext rfl
    refine List.mem_map.mpr ⟨j,?_,he⟩
    simp only [List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,bne_iff_ne]
    exact ⟨fun h => h0 (he.symm.trans (congrArg stacks h)),
      fun h => h52 (he.symm.trans (congrArg stacks h))⟩

def ready (W : Nat) (a : Data) (p : Poly) : Prop :=
  a.stacks 0 = word p ∧ a.stacks 52 = List.replicate W true ∧
  a.stacks 57 = [] ∧ ∀ i ∈ scratchPorts, a.stacks i = []

def step (productMode : Bool) (p q : Poly) : Poly :=
  if productMode then mul p q else add p q

def loadRight : Code := ArchiveTransfer.reverse 56 49 72 73
def loadLeft : Code := ArchiveTransfer.forward 0 57 51 72 73
def setPositive : Code := RecordPrograms.atom (.set 71 false)
def body (productMode : Bool) : Cmd 72 55 :=
  if productMode then PolynomialAssembly.multiply else PolynomialAssembly.accumulate

def prepare (productMode : Bool) : Code :=
  .seq loadRight (if productMode then loadLeft else setPositive)

def callback (productMode : Bool) : Code :=
  .seq (prepare productMode)
    (.seq (liftCommand (body productMode) 49 0 regs stacks)
      (ProducerFieldLoader.clearMany 72 73 scratchPorts))

def command (productMode : Bool) : Code :=
  RecordPrograms.iterate outer (callback productMode)

/-- Prefix-local arithmetic hypotheses, using the existing product and
signed accumulation bounds. No closure under arbitrary factor repeats. -/
def admitted (mode : Bool) (H W C D E B : Nat) (p q : Poly) : Prop :=
  KeysWithin (BoundedKey W D) p ∧
  KeysWithin (BoundedKey W (if mode then E else D)) q ∧
  (if mode then coefficientMass p*coefficientMass q ≤ 2^B ∧
    (∀ t ∈ p++q, t.1.length = W ∧
      (∀ x ∈ t.1, x ≤ 2^H) ∧ t.2.natAbs ≤ 2^C)
  else (keys p).Nodup ∧ coefficientMass p+coefficientMass q ≤ 2^B)

def arithmeticCost (mode : Bool) (H W C D E B : Nat) (p q : Poly) : Nat :=
  if mode then 8+MeasuredPolynomialProduct.productAllowance H W C D E B p.length q.length
  else 6+SignedAccumulationRuntime.allowance W D B q.length

/-- One local invocation for either arithmetic operation. -/
theorem body_eval (mode : Bool) (H W C D E B : Nat) (p q : Poly)
    (a : StructuredProgram.State 72 55)
    (h0 : a.stacks 0 = if mode then [] else word p)
    (h51 : a.stacks 51 = if mode then word p else [])
    (h49 : a.stacks 49 = word q)
    (h52 : a.stacks 52 = List.replicate W true)
    (hs : mode = false → a.regs 71 = false)
    (hz : ∀ i : Fin 55, i ≠ 0 → i ≠ 49 → i ≠ 51 → i ≠ 52 → a.stacks i = [])
    (ha : admitted mode H W C D E B p q) :
    ∃ t b, Eval (body mode) t a b ∧
      t ≤ arithmeticCost mode H W C D E B p q ∧
      b.stacks 0 = word (step mode p q) ∧ b.stacks 52 = a.stacks 52 := by
  cases mode
  · obtain ⟨hp,hq,hn,hm⟩ := ha
    obtain ⟨t,b,he,ht,hout,hw⟩ := accumulate_eval W D B 1 p q a
      (by decide) (by simpa using hs rfl) (by simpa [word] using h0) h49 h52 hz hp hn hq hm
    rw [RetrievalCollisionFold.scaled_one] at hout
    exact ⟨t,b,he,ht,hout,hw⟩
  · obtain ⟨hp,hq,hm,hi⟩ := ha
    obtain ⟨t,b,he,ht,hout,hw⟩ := multiply_eval H W C D E B p q a h51 h49
      (fun i h49 h51 h52 => by
        by_cases h : i = 0
        · subst i; exact h0
        · exact hz i h h49 h51 h52) hp hq hm hi
    exact ⟨t,b,he,ht,hout,hw⟩

/-- Physical input setup, including both reversals of the left operand
when multiplying. A signed sum leaves the accumulator where it is. -/
theorem prepare_eval (mode : Bool) (W : Nat) (p q : Poly) (a : Data)
    (hr : ready W a p) (hq : a.stacks 56 = (word q).reverse) :
    ∃ t b, Eval (prepare mode) t a b ∧ t ≤ 3*(word q).length+6*(word p).length+10 ∧
      b.stacks 0 = (if mode then [] else word p) ∧
      b.stacks 51 = (if mode then word p else []) ∧ b.stacks 49 = word q ∧
      b.stacks 52 = List.replicate W true ∧ b.stacks 56 = [] ∧ b.stacks 57 = [] ∧
      (mode = false → b.regs 71 = false) ∧
      (∀ i : Fin 55, i ≠ 0 → i ≠ 49 → i ≠ 51 → i ≠ 52 → b.stacks (stacks i) = []) ∧
      b.stacks 55 = a.stacks 55 ∧ (∀ j : Fin 77, 74 ≤ j.val → b.regs j = a.regs j) := by
  obtain ⟨c,hc,hc56,hc49,hcf,hcr⟩ := ArchiveTransfer.reverse_eval 56 49 72 73
    (by decide) (by decide) a (word q) hq (hr.2.2.2 49 (by decide))
  have hc0 := (hcf 0 (by decide) (by decide)).trans hr.1
  have hc51 := (hcf 51 (by decide) (by decide)).trans (hr.2.2.2 51 (by decide))
  have hc52 := (hcf 52 (by decide) (by decide)).trans hr.2.1
  have hc57 := (hcf 57 (by decide) (by decide)).trans hr.2.2.1
  have hc55 := hcf 55 (by decide) (by decide)
  have hcz (i : Fin 55) (h0 : i ≠ 0) (h49 : i ≠ 49) (h51 : i ≠ 51) (h52 : i ≠ 52) :
      c.stacks (stacks i) = [] := by
    have hi := i.isLt
    have hne : stacks i ≠ 56 := by intro h; have := congrArg (fun j : Fin 58 => j.val) h; omega
    have hne' : stacks i ≠ 49 := fun h => h49 (stacks_inj h)
    exact (hcf _ hne hne').trans (hr.2.2.2 _ ((scratch_mem _).mpr
      ⟨hi,fun h => h0 (stacks_inj h),fun h => h52 (stacks_inj h)⟩))
  cases mode
  · let b := (StructuredProgram.Atom.set (71 : Fin 77) false : StructuredProgram.Atom 77 58).eval c
    have hb : Eval setPositive 1 c b := .base (.atom _ _)
    refine ⟨_,b,hc.seq hb,by omega,hc0,hc51,hc49,hc52,hc56,hc57,?_,hcz,hc55,?_⟩
    · intro _; rfl
    · intro j hj
      have h71 : j ≠ 71 := by intro h; subst j; omega
      have h72 : j ≠ 72 := by intro h; subst j; omega
      have h73 : j ≠ 73 := by intro h; subst j; omega
      simpa [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,h71] using hcr j h72 h73
  · obtain ⟨b,hb,h0,h57,h51,hbf,hbr⟩ := ArchiveTransfer.forward_eval 0 57 51 72 73
      (by decide) (by decide) (by decide) (by decide) c (word p) hc0 hc57 hc51
    refine ⟨_,b,hc.seq hb,by omega,h0,h51,
      (hbf 49 (by decide) (by decide) (by decide)).trans hc49,
      (hbf 52 (by decide) (by decide) (by decide)).trans hc52,
      (hbf 56 (by decide) (by decide) (by decide)).trans hc56,h57,by simp,?_,
      (hbf 55 (by decide) (by decide) (by decide)).trans hc55,?_⟩
    · intro i h0 h49 h51 h52
      have hi := i.isLt
      have h57 : stacks i ≠ 57 := by intro h; have := congrArg (fun j : Fin 58 => j.val) h; omega
      exact (hbf _ (fun h => h0 (stacks_inj h)) h57 (fun h => h51 (stacks_inj h))).trans
        (hcz i h0 h49 h51 h52)
    · intro j hj
      have h72 : j ≠ 72 := by intro h; subst j; omega
      have h73 : j ≠ 73 := by intro h; subst j; omega
      exact (hbr j h72 h73).trans (hcr j h72 h73)

def visitCost (mode : Bool) (H W C D E B : Nat) (p q : Poly) : Nat :=
  let T := arithmeticCost mode H W C D E B p q
  3*(word q).length+6*(word p).length+10+(T+1)+
    55*(2*((word p).length+(word q).length+W+T+1)+3)

/-- Local arithmetic and cleanup use only the private workspace.
The unread outer source is preserved regardless of its length. -/
theorem callback_eval (mode : Bool) (H W C D E B : Nat) (p q : Poly)
    (a : Data) (hr : ready W a p) (hq : a.stacks 56 = (word q).reverse)
    (ha : admitted mode H W C D E B p q) :
    ∃ t b, Eval (callback mode) t a b ∧ t ≤ visitCost mode H W C D E B p q ∧
      ready W b (step mode p q) ∧ b.stacks 55 = a.stacks 55 ∧ b.stacks 56 = [] ∧
      (∀ j : Fin 77, 74 ≤ j.val → b.regs j = a.regs j) := by
  obtain ⟨u,c,hc,hu,h0,h51,h49,h52,h56,h57,hs,hz,h55,hctrl⟩ :=
    prepare_eval mode W p q a hr hq
  let x := projectState regs stacks c
  obtain ⟨t,y,he,ht,hy0,hy52⟩ := body_eval mode H W C D E B p q x
    h0 h51 h49 h52 hs hz ha
  let d := embedState regs stacks c y
  have hd := eval_liftCommand_from_state (body mode) 49 0 regs stacks c regs_inj stacks_inj he
  have hframe (i : Fin 58) (hi : 55 ≤ i.val) : d.stacks i = c.stacks i := by
    apply embedState_stack_frame regs stacks c y i
    rintro ⟨j,hj⟩
    have h := congrArg (fun i : Fin 58 => i.val) hj
    have hj' := j.isLt
    change j.val = i.val at h
    omega
  obtain ⟨v,b,hb,hv,hbs,hbr⟩ := ProducerFieldLoader.clearMany_eval 72 73 scratchPorts d
  have hkeep (i : Fin 58) (hi : i ∉ scratchPorts) : b.stacks i = d.stacks i := by
    rw [hbs,ProducerFieldLoader.clearManyStacks_apply,if_neg hi]
  have hclean (i : Fin 58) (hi : i ∈ scratchPorts) : b.stacks i = [] := by
    rw [hbs,ProducerFieldLoader.clearManyStacks_apply,if_pos hi]
  have hlen (i : Fin 55) : (x.stacks i).length ≤
      (word p).length+(word q).length+W := by
    by_cases hi0 : i = 0
    · subst i; change (c.stacks 0).length ≤ _; rw [h0]; cases mode <;> simp <;> omega
    by_cases hi49 : i = 49
    · subst i; change (c.stacks 49).length ≤ _; rw [h49]; omega
    by_cases hi51 : i = 51
    · subst i; change (c.stacks 51).length ≤ _; rw [h51]; cases mode <;> simp <;> omega
    by_cases hi52 : i = 52
    · subst i; change (c.stacks 52).length ≤ _; rw [h52,List.length_replicate]; omega
    rw [show x.stacks i = [] from hz i hi0 hi49 hi51 hi52]
    simp
  have hwork (i : Fin 58) (hi : i ∈ scratchPorts) :
      (d.stacks i).length ≤ (word p).length+(word q).length+W+
        arithmeticCost mode H W C D E B p q+1 := by
    let j : Fin 55 := ⟨i.val,((scratch_mem i).mp hi).1⟩
    have hj : stacks j = i := Fin.ext rfl
    have h := RetrievalCandidateTraversal.trace_stack_growth
      (compiled (body mode) 49 0) (compiled_halt_trace he 49 0) j
    change (y.stacks j).length ≤ (x.stacks j).length+(t+1) at h
    rw [← hj,embedState_stack regs stacks c y stacks_inj j]
    have hl := hlen j
    omega
  have hsum : ∀ ps : List (Fin 58), (∀ i ∈ ps, i ∈ scratchPorts) →
      (ps.map fun i => 2*(d.stacks i).length+3).sum ≤ ps.length*
        (2*((word p).length+(word q).length+W+arithmeticCost mode H W C D E B p q+1)+3) := by
    intro ps
    induction ps with
    | nil => simp
    | cons i is ih =>
      intro hh
      have hi := hwork i (hh i (by simp))
      have hrest := ih (fun j hj => hh j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have hbnd := hsum scratchPorts (by intros; assumption)
  have hcard : scratchPorts.length ≤ 55 := by
    unfold scratchPorts
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hbound := Nat.mul_le_mul_right
    (2*((word p).length+(word q).length+W+arithmeticCost mode H W C D E B p q+1)+3) hcard
  refine ⟨_,b,hc.seq (hd.seq hb),?_,⟨?_,?_,?_,hclean⟩,?_,?_,?_⟩
  · unfold visitCost; omega
  · exact (hkeep 0 (by decide)).trans
      ((embedState_stack regs stacks c y stacks_inj 0).trans hy0)
  · exact (hkeep 52 (by decide)).trans
      ((embedState_stack regs stacks c y stacks_inj 52).trans (hy52.trans h52))
  · exact (hkeep 57 (by decide)).trans ((hframe 57 (by decide)).trans h57)
  · exact (hkeep 55 (by decide)).trans ((hframe 55 (by decide)).trans h55)
  · exact (hkeep 56 (by decide)).trans ((hframe 56 (by decide)).trans h56)
  · intro j hj
    have h72 : j ≠ 72 := by intro h; subst j; omega
    have h73 : j ≠ 73 := by intro h; subst j; omega
    have hf : d.regs j = c.regs j := by
      apply embedState_register_frame regs stacks c y j
      rintro ⟨i,hi⟩
      have h := congrArg (fun i : Fin 77 => i.val) hi
      have hil := i.isLt
      omega
    exact (hbr j h72 h73).trans (hf.trans (hctrl j hj))

/-- One prefix theorem serves product and sum. The caller supplies only
the mathematical admission and resource bounds for actual prefixes. -/
theorem command_eval (mode : Bool) (H W C D E B : Nat)
    (items : List Poly) (initial : Poly) (cost : Poly → Nat)
    (hadm : ∀ pre q rest, items = pre++q::rest →
      admitted mode H W C D E B (pre.foldl (step mode) initial) q ∧
      visitCost mode H W C D E B (pre.foldl (step mode) initial) q ≤ cost q)
    (a : Data) (hready : ready W a initial) (suffix : List Bool) (v pr f : Bool) :
    ∃ n next, n ≤ 3+MeasuredPolynomialFold.budget word cost items ∧
      ready W next (items.foldl (step mode) initial) ∧
      Eval (command mode) n
        (RecordPrograms.state outer a v pr f (encodeRecords (items.map word)++suffix) [])
        (RecordPrograms.state outer next false true false suffix []) := by
  apply OrderedPolynomialFold.iterate_eval outer (callback mode) word (step mode) (ready W) cost
    items initial _ suffix a hready v pr f
  intro pre q rest hsplit base tail hb
  let d := RecordPrograms.state outer base false true false tail (word q).reverse
  have hframe (i : Fin 58) (h55 : i ≠ 55) (h56 : i ≠ 56) :
      d.stacks i = base.stacks i :=
    RecordPrograms.state_stack_frame outer base false true false tail (word q).reverse i h55 h56
  have hr : ready W d (pre.foldl (step mode) initial) := by
    refine ⟨(hframe 0 (by decide) (by decide)).trans hb.1,
      (hframe 52 (by decide) (by decide)).trans hb.2.1,
      (hframe 57 (by decide) (by decide)).trans hb.2.2.1,?_⟩
    intro i hi
    have h := ((scratch_mem i).mp hi).1
    have h55 : i ≠ 55 := by intro h'; subst i; omega
    have h56 : i ≠ 56 := by intro h'; subst i; omega
    exact (hframe i h55 h56).trans (hb.2.2.2 i hi)
  obtain ⟨ha,hcost⟩ := hadm pre q rest hsplit
  obtain ⟨t,b,he,ht,hr',h55,h56,hctrl⟩ :=
    callback_eval mode H W C D E B _ q d hr (RecordPrograms.state_payload _ _ _ _ _ _ _) ha
  refine ⟨t,b,ht.trans hcost,hr',?_⟩
  rw [RecordPrograms.state_eq_self outer b false true false tail []
    ((hctrl 74 (by decide)).trans (RecordPrograms.state_tag _ _ _ _ _ _ _))
    ((hctrl 75 (by decide)).trans (RecordPrograms.state_present _ _ _ _ _ _ _))
    ((hctrl 76 (by decide)).trans (RecordPrograms.state_found _ _ _ _ _ _ _))
    (h55.trans (RecordPrograms.state_source _ _ _ _ _ _ _)) h56]
  exact he

#print axioms command_eval
end Fold
end GIR.Complexity.PolynomialAssembly
