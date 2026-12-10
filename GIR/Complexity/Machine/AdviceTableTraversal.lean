import GIR.Complexity.Machine.AdviceTableRecordLoading

/-! Exact measured advice-table traversal on typed, mass-admitted records. -/
namespace GIR.Complexity.AdviceTableTraversal
open GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open AdviceBucketEnvelope (scan step remaining_step head_admission)
open AdviceConstant (mass)
set_option maxHeartbeats 200000

theorem coreRegs_inj : Function.Injective coreRegs := Fin.castAdd_injective 15 6
theorem coreStacks_inj : Function.Injective coreStacks := Fin.castAdd_injective 6 7

theorem addEntry_eval (r : Fin 21 → Bool) (a : SignedTotals) (s u : Mask) (z : Int)
    (tail : List Bool) (B : Nat) (hl : u.length = s.length)
    (hsgn : r 14 = decide (z < 0)) (ha : a.positive+a.negative ≤ 2^B)
    (hz : z.natAbs ≤ 2^B) :
    ∃ q n, Eval addEntry n (work r a s tail [] (binaryNat z.natAbs) u s [] [])
      (clean q (AdviceBucketEnvelope.step s a (u,z)) s tail []) ∧
      n ≤ 8*u.length+33*B+107 ∧ control r q := by
  let d := work r a s tail [] (binaryNat z.natAbs) u s [] []
  let v := projectState coreRegs coreStacks d
  have hrep : AccumulatorExecution.represents (AdviceContributionMachine.view v) a := ⟨rfl,rfl⟩
  obtain ⟨n,b,hb,hn,hout,h2,h3,h4,h5⟩ := AdviceContributionMachine.bounded_command_eval
    v a u s z B hl rfl rfl rfl hsgn rfl hrep ha hz
  let c := embedState coreRegs coreStacks d b
  have he := eval_liftCommand_from_state AdviceContributionMachine.command 4 0
    coreRegs coreStacks d coreRegs_inj coreStacks_inj hb
  have hp : b.stacks 0 = binaryNat (AdviceBucketEnvelope.step s a (u,z)).positive := hout.1
  have hq : b.stacks 1 = binaryNat (AdviceBucketEnvelope.step s a (u,z)).negative := hout.2
  have hstate : c = clean c.regs (AdviceBucketEnvelope.step s a (u,z)) s tail [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i
      · exact (embedState_stack coreRegs coreStacks d b coreStacks_inj 0).trans hp
      · exact (embedState_stack coreRegs coreStacks d b coreStacks_inj 1).trans hq
      · exact (embedState_stack coreRegs coreStacks d b coreStacks_inj 2).trans h2
      · exact (embedState_stack coreRegs coreStacks d b coreStacks_inj 3).trans h3
      · exact (embedState_stack coreRegs coreStacks d b coreStacks_inj 4).trans h4
      · exact (embedState_stack coreRegs coreStacks d b coreStacks_inj 5).trans h5
      all_goals exact embedState_stack_frame coreRegs coreStacks d b _ (by decide)
  refine ⟨c.regs,n+1,hstate ▸ he,by omega,?_⟩
  intro i hi
  apply embedState_register_frame
  rintro ⟨j,hj⟩
  have hval := congrArg (fun k : Fin 21 => k.val) hj
  change j.val = i.val at hval
  omega

/-- Exact physical record unpacking (with the source-order sequence). -/
theorem unpack_eval (r : Fin 21 → Bool) (a : SignedTotals) (s u : Mask) (z : Int)
    (tail : List Bool) :
    ∃ q, Eval unpack (3*(payload (u,z)).length+3 +
        ((9*u.length+8)+((9*(binaryNat z.natAbs).length+8)+(17+2))))
      (work r a s tail (payload (u,z)).reverse [] [] s [] [])
      (work q a s tail [] (binaryNat z.natAbs) u s [] []) ∧
      q 14 = decide (z < 0) ∧ control r q := by
  let m := binaryNat z.natAbs
  let neg := decide (z < 0)
  obtain ⟨r1,h1,c1⟩ := transfer_eval r a s tail (payload (u,z))
  obtain ⟨r2,h2,c2⟩ := load_key_eval r1 a s tail u (encodeRecords [m,[neg]])
  obtain ⟨r3,h3,c3⟩ := load_magnitude_eval r2 a s tail m (encodeRecords [[neg]]) u
  obtain ⟨r4,h4,c4⟩ := load_sign_eval r3 a s tail [neg] [false] u m
  obtain ⟨r5,h5,hs,c5⟩ := sign_eval r4 a s tail u m neg
  refine ⟨r5,?_,hs,control_trans c1 (control_trans c2 (control_trans c3 (control_trans c4 c5)))⟩
  exact h1.seq (h2.seq (h3.seq (h4.seq h5)))

def callbackCost (W B : Nat) (e : Mask × Int) : Nat :=
  7*W + 3*(payload e).length + 17*e.1.length +
    9*(binaryNat e.2.natAbs).length + 33*B + 174

theorem callback_eval (r : Fin 21 → Bool) (a : SignedTotals) (s u : Mask) (z : Int)
    (tail : List Bool) (B : Nat) (hl : u.length = s.length)
    (ha : a.positive+a.negative ≤ 2^B) (hz : z.natAbs ≤ 2^B) :
    ∃ q n, Eval callback n (clean r a s tail (payload (u,z)).reverse)
      (clean q (AdviceBucketEnvelope.step s a (u,z)) s tail []) ∧
      n ≤ callbackCost s.length B (u,z) ∧ control r q := by
  let bits := payload (u,z)
  obtain ⟨r1,n1,h1,hn1,c1⟩ := reset_eval r a s tail bits.reverse
  obtain ⟨r2,h2,c2⟩ := restore_eval r1 a s tail bits.reverse
  obtain ⟨r3,h3,hs3,c3⟩ := unpack_eval r2 a s u z tail
  obtain ⟨r4,n4,h4,hn4,c4⟩ := addEntry_eval r3 a s u z tail B hl hs3 ha hz
  let t := 3*bits.length+3 + ((9*u.length+8)+((9*(binaryNat z.natAbs).length+8)+(17+2)))
  refine ⟨r4,n1+((7*s.length+8)+(t+n4)),h1.seq (h2.seq (h3.seq h4)),?_,
    control_trans c1 (control_trans c2 (control_trans c3 c4))⟩
  unfold callbackCost t bits
  simp only
  omega

def controls (r : Fin 21 → Bool) (v p f : Bool) : Fin 21 → Bool :=
  Function.update (Function.update (Function.update r 18 v) 19 p) 20 f

theorem outer_state_clean (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask)
    (v p f : Bool) (tail bits : List Bool) :
    RecordPrograms.state outer (clean r a s [] []) v p f tail bits =
      clean (controls r v p f) a s tail bits := by
  apply congrArg₂ StructuredProgram.State.mk
  · rfl
  · funext i
    fin_cases i <;> rfl

theorem outer_state_clean_output (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask)
    (tail bits : List Bool) (ht : r 18 = false) (hp : r 19 = true) (hf : r 20 = false) :
    RecordPrograms.state outer (clean r a s [] []) false true false tail bits =
      clean r a s tail bits := by
  rw [outer_state_clean]
  have he : controls r false true false = r := by
    funext i
    by_cases h1 : i = 18 <;> by_cases h2 : i = 19 <;> by_cases h3 : i = 20 <;>
      simp_all [controls]
  rw [he]

/-- The scan of unconsumed records and the canonical current buckets must
recover the same fixed result. A consumable mass invariant pays for the
next physical callback. -/
def invariant (s : Mask) (B : Nat) (target : SignedTotals)
    (entries : List (Mask × Int)) (base : Data) : Prop :=
  ∃ r a, base = clean r a s [] [] ∧ scan s a entries = target ∧
    a.positive+a.negative+mass entries ≤ 2^B ∧
    (∀ e ∈ entries, e.1.length = s.length)

theorem contract (s : Mask) (B : Nat) (target : SignedTotals) (suffix : List Bool) :
    IndexedRecordTraversal.Contract outer callback payload (callbackCost s.length B)
      (invariant s B target) suffix := by
  intro e es base h
  obtain ⟨r,a,rfl,hscan,hmass,hw⟩ := h
  obtain ⟨ha,hz⟩ := head_admission a e es B hmass
  let tail := Encoding.encodeList id (es.map payload) ++ suffix
  let q := controls r false true false
  have hl := hw e (by simp)
  obtain ⟨p,n,he,hn,hctrl⟩ := callback_eval q a s e.1 e.2 tail B hl ha hz
  have ht : p 18 = false := (hctrl 18 (by decide)).trans (by simp [q,controls])
  have hp : p 19 = true := (hctrl 19 (by decide)).trans (by simp [q,controls])
  have hf : p 20 = false := (hctrl 20 (by decide)).trans (by simp [q,controls])
  let next := clean p (step s a e) s [] []
  refine ⟨n,next,hn,?_,?_⟩
  · refine ⟨p,step s a e,rfl,hscan,(remaining_step s a e es).trans hmass,?_⟩
    intro e' he'
    exact hw e' (by simp [he'])
  · rw [outer_state_clean,show RecordPrograms.state outer next false true false tail [] = clean p (step s a e) s tail [] from outer_state_clean_output p _ s tail [] ht hp hf]
    exact he

/-- The existing signed advice callback now has a semantic costed loop
adapter. The common dimension must cover the concrete per-record bound;
the parser, callback, control update and terminal guard are unchanged.
Initial framing is still handled by typed_traversal_eval. -/
def adviceLoopPlan (s : Mask) (B : Nat) (target : SignedTotals)
    (suffix : List Bool) (C d : Nat) :=
  IndexedRecordTraversal.loopPlan outer callback payload (callbackCost s.length B)
    (invariant s B target) suffix (contract s B target suffix) C d

/-- Unconditional full traversal for typed, mass-admitted serialized input.
Only the actual preloaded query, canonical buckets, and framed list are
required; no abstract callback admission is a premise. -/
theorem typed_traversal_eval (s : Mask) (B : Nat) (a : SignedTotals)
    (entries : List (Mask × Int)) (r : Fin 21 → Bool) (suffix : List Bool)
    (hmass : a.positive+a.negative+mass entries ≤ 2^B)
    (hw : ∀ e ∈ entries, e.1.length = s.length) (v p f : Bool) :
    ∃ n q, n ≤ 3 + IndexedRecordTraversal.budget payload (callbackCost s.length B) entries ∧
      Eval command n
        (RecordPrograms.state outer (clean r a s [] []) v p f
          (Encoding.encodeList id (entries.map payload) ++ suffix) [])
        (RecordPrograms.state outer (clean q (scan s a entries) s [] []) false true false suffix []) := by
  let target := scan s a entries
  have hi : invariant s B target entries (clean r a s [] []) := ⟨r,a,rfl,rfl,hmass,hw⟩
  obtain ⟨n,next,hn,hnext,he⟩ := IndexedRecordTraversal.iterate_run outer callback payload
    (callbackCost s.length B) (invariant s B target) suffix (contract s B target suffix)
    entries (clean r a s [] []) hi v p f
  obtain ⟨q,b,hbase,hb,_,_⟩ := hnext
  change b = target at hb
  rw [hbase,hb] at he
  exact ⟨n,q,hn,he⟩

/-- The public low-order advice enumeration is admitted by key width;
its signed readout is the original retrieval constant. -/
theorem advice_constant_eval (s : Mask) (d B : Nat) (vs : List Int)
    (r : Fin 21 → Bool) (suffix : List Bool)
    (hl : (hintKeys s.length d).length = vs.length)
    (hmass : mass ((hintKeys s.length d).zip vs) ≤ 2^B)
    (v p f : Bool) :
    ∃ n q a, n ≤ 3 + IndexedRecordTraversal.budget payload
        (callbackCost s.length B) ((hintKeys s.length d).zip vs) ∧
      Eval command n
        (RecordPrograms.state outer (clean r ⟨0,0⟩ s [] []) v p f
          (encodeRecords (records (hintKeys s.length d) vs) ++ suffix) [])
        (RecordPrograms.state outer (clean q a s [] []) false true false suffix []) ∧
      a.value = GIR.Linear.constant s d (lookup (hintKeys s.length d) vs) := by
  let entries := (hintKeys s.length d).zip vs
  have hw : ∀ e ∈ entries, e.1.length = s.length := by
    intro e he
    have hk : e.1 ∈ hintKeys s.length d := by
      have hh := List.of_mem_zip (show (e.1,e.2) ∈ (hintKeys s.length d).zip vs from he)
      exact hh.1
    exact (mem_hintKeys _ _ _).mp hk |>.1
  obtain ⟨n,q,hn,he⟩ := typed_traversal_eval s B ⟨0,0⟩ entries r suffix
    (by simpa using hmass) hw v p f
  exact ⟨n,q,scan s ⟨0,0⟩ entries,hn,he,AdviceBucketEnvelope.exact s d vs hl⟩

#print axioms addEntry_eval
#print axioms unpack_eval
#print axioms callback_eval
#print axioms outer_state_clean
#print axioms contract
#print axioms adviceLoopPlan
#print axioms typed_traversal_eval
#print axioms advice_constant_eval
end GIR.Complexity.AdviceTableTraversal
