import GIR.Complexity.Machine.AdviceTableBudget

/-! Port composition for the measured signed coefficient finalizer. The
actual arithmetic implementation is supplied by the canonical coefficient
module, not recreated in the traversal. -/
namespace GIR.Complexity.AdviceTableTraversal
open GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open AdviceConstant (mass)

def finalizerRegs : Fin 14 → Fin 21 := Fin.castAdd 7
def finalizerStacks : Fin 8 → Fin 13 := ![0,1,2,3,4,5,9,10]
theorem finalizerRegs_inj : Function.Injective finalizerRegs := Fin.castAdd_injective 14 7
theorem finalizerStacks_inj : Function.Injective finalizerStacks := by decide

def finalizerView (a : Data) := projectState finalizerRegs finalizerStacks a

def finalizerReady (d : StructuredProgram.State 14 8) : Prop :=
  ∀ i : Fin 8, 2 ≤ i.val → d.stacks i = []

def finalizerCost (B : Nat) : Nat := 100*(2*B+3)^2+134*(2*B+3)+62

def finalize (finish : Cmd 14 8) : Code :=
  liftCommand finish 0 2 finalizerRegs finalizerStacks

/-- Measured canonical coefficient arithmetic interface. -/
def FinalizerContract (finish : Cmd 14 8) : Prop :=
  ∀ (d : StructuredProgram.State 14 8) (p n : Nat), finalizerReady d →
    d.stacks 0 = binaryNat p → d.stacks 1 = binaryNat n →
    ∃ t b, Eval finish t d b ∧
      t ≤ 100*((d.stacks 0).length+(d.stacks 1).length+1)^2+
        134*((d.stacks 0).length+(d.stacks 1).length+1)+61 ∧
      b.stacks = Function.update d.stacks 2 (binaryNat ((p : Int)-n).natAbs) ∧
      b.regs 10 = decide ((p : Int)-n < 0)

theorem finalizer_cost_mono (x y : Nat) (h : x ≤ y) :
    100*x^2+134*x+62 ≤ 100*y^2+134*y+62 := by
  have hsq : x^2 ≤ y^2 := by
    simp only [pow_two]
    exact Nat.mul_le_mul h h
  omega

/-- Lift the measured finalizer onto the actual canonical bucket ports.
The query archive, outer suffix, original buckets and all other stacks
are preserved. Only the magnitude output and low registers change. -/
theorem finalize_eval (finish : Cmd 14 8) (hf : FinalizerContract finish)
    (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask) (tail : List Bool)
    (B : Nat) (hmass : a.positive+a.negative ≤ 2^B) :
    ∃ t b, Eval (finalize finish) t (clean r a s tail []) b ∧
      t ≤ finalizerCost B ∧
      b.stacks = Function.update (clean r a s tail []).stacks 2 (binaryNat a.value.natAbs) ∧
      b.regs 10 = decide (a.value < 0) ∧ control r b.regs := by
  let d := clean r a s tail []
  let v := finalizerView d
  have hr : finalizerReady v := by
    intro i hi
    fin_cases i <;> first | contradiction | rfl
  obtain ⟨n,w,he,hn,hs,hsgn⟩ := hf v a.positive a.negative hr rfl rfl
  let b := embedState finalizerRegs finalizerStacks d w
  have hb := eval_liftCommand_from_state finish 0 2 finalizerRegs finalizerStacks d
    finalizerRegs_inj finalizerStacks_inj he
  have hp : (v.stacks 0).length ≤ B+1 := by
    change (binaryNat a.positive).length ≤ B+1
    exact binaryNat_length_le (by omega : a.positive ≤ 2^B)
  have hq : (v.stacks 1).length ≤ B+1 := by
    change (binaryNat a.negative).length ≤ B+1
    exact binaryNat_length_le (by omega : a.negative ≤ 2^B)
  have hcost := finalizer_cost_mono ((v.stacks 0).length+(v.stacks 1).length+1) (2*B+3) (by omega)
  refine ⟨n+1,b,hb,?_,?_,?_,?_⟩
  · unfold finalizerCost
    omega
  · funext i
    fin_cases i
    all_goals first
      | (have h := embedState_stack finalizerRegs finalizerStacks d w finalizerStacks_inj 0
         rw [hs] at h; exact h)
      | (have h := embedState_stack finalizerRegs finalizerStacks d w finalizerStacks_inj 1
         rw [hs] at h; exact h)
      | (have h := embedState_stack finalizerRegs finalizerStacks d w finalizerStacks_inj 2
         rw [hs] at h; exact h)
      | (have h := embedState_stack finalizerRegs finalizerStacks d w finalizerStacks_inj 3
         rw [hs] at h; exact h)
      | (have h := embedState_stack finalizerRegs finalizerStacks d w finalizerStacks_inj 4
         rw [hs] at h; exact h)
      | (have h := embedState_stack finalizerRegs finalizerStacks d w finalizerStacks_inj 5
         rw [hs] at h; exact h)
      | (have h := embedState_stack finalizerRegs finalizerStacks d w finalizerStacks_inj 6
         rw [hs] at h; exact h)
      | (have h := embedState_stack finalizerRegs finalizerStacks d w finalizerStacks_inj 7
         rw [hs] at h; exact h)
      | exact embedState_stack_frame finalizerRegs finalizerStacks d w _ (by decide)
  · exact (embedState_register finalizerRegs finalizerStacks d w finalizerRegs_inj 10).trans hsgn
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    have hval := congrArg (fun k : Fin 21 => k.val) hj
    change j.val = i.val at hval
    omega

/-- Run the whole serialized advice traversal and canonicalize the signed
result on the same physical state. No bucket word is reconstructed by a
host integer operation. -/
theorem traverse_finalize_eval (finish : Cmd 14 8) (hf : FinalizerContract finish)
    (s : Mask) (d B : Nat) (vs : List Int) (r : Fin 21 → Bool) (suffix : List Bool)
    (hl : (hintKeys s.length d).length = vs.length)
    (hmass : mass ((hintKeys s.length d).zip vs) ≤ 2^B) (v p f : Bool) :
    let entries := (hintKeys s.length d).zip vs
    let z := GIR.Linear.constant s d (lookup (hintKeys s.length d) vs)
    ∃ t b, Eval (.seq command (finalize finish)) t
        (RecordPrograms.state outer (clean r ⟨0,0⟩ s [] []) v p f
          (encodeRecords (records (hintKeys s.length d) vs) ++ suffix) []) b ∧
      t ≤ 3+entries.length*(42*s.length+60*B+289)+finalizerCost B ∧
      b.stacks 2 = binaryNat z.natAbs ∧ b.regs 10 = decide (z < 0) ∧
      b.stacks 6 = s ∧ b.stacks 7 = suffix := by
  let entries := (hintKeys s.length d).zip vs
  let z := GIR.Linear.constant s d (lookup (hintKeys s.length d) vs)
  have hw : ∀ e ∈ entries, e.1.length = s.length := by
    intro e he
    exact (mem_hintKeys _ _ _).mp (List.of_mem_zip (show (e.1,e.2) ∈ (hintKeys s.length d).zip vs from he)).1 |>.1
  obtain ⟨n,q,hn,he⟩ := typed_traversal_eval s B ⟨0,0⟩ entries r suffix
    (by simpa using hmass) hw v p f
  let a := AdviceBucketEnvelope.scan s ⟨0,0⟩ entries
  have hmass' : mass entries ≤ 2^B := hmass
  have ha : a.positive+a.negative ≤ 2^B := by
    have h := AdviceBucketEnvelope.scan_mass s ⟨0,0⟩ entries
    change a.positive+a.negative ≤ 0+0+mass entries at h
    omega
  have hv : a.value = z := AdviceBucketEnvelope.exact s d vs hl
  change Eval command n _ (RecordPrograms.state outer (clean q a s [] []) false true false suffix []) at he
  rw [outer_state_clean q a s false true false suffix []] at he
  obtain ⟨m,b,hb,hm,hbs,hs,_⟩ := finalize_eval finish hf (controls q false true false) a s suffix B ha
  have hbudget := budget_le s.length B entries hw hmass
  refine ⟨n+m,b,he.seq hb,?_,?_,hs.trans (congrArg (fun x : Int => decide (x < 0)) hv),?_,?_⟩
  · change n+m ≤ 3+entries.length*(42*s.length+60*B+289)+finalizerCost B
    omega
  · rw [hbs,Function.update_self,hv]
  · rw [hbs,Function.update_of_ne (by decide : (6 : Fin 13) ≠ 2)]
    rfl
  · rw [hbs,Function.update_of_ne (by decide : (7 : Fin 13) ≠ 2)]
    rfl

#print axioms finalize_eval
#print axioms traverse_finalize_eval
end GIR.Complexity.AdviceTableTraversal
