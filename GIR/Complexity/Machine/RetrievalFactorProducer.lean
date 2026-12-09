import GIR.Complexity.Machine.RetrievalCandidateTraversal
import GIR.Complexity.Machine.RetrievalCollisionFold
import GIR.Complexity.Machine.AdviceScalarRecord

/-! Shared-port linking of the three physical factor stages. Candidate
collector port 24 is collision input port 55, and scalar collector port 17
is sparse accumulator port 0. All other work ports are disjoint. No
semantic encode/decode instruction or uncharged transfer is inserted. -/
namespace GIR.Complexity.RetrievalFactorProducer
open GIR.Algebra GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev Data := StructuredProgram.State 142 123
abbrev Code := Cmd 142 123
open RetrievalCandidateTraversal (Candidate)

def collisionRegs : Fin 75 → Fin 142 := Fin.castAdd 67
def collisionStacks : Fin 57 → Fin 123 := Fin.castAdd 66
def candidateRegs (i : Fin 42) : Fin 142 := ⟨75+i.val,by omega⟩
def candidateStacks (i : Fin 48) : Fin 123 :=
  if i = 24 then 55 else ⟨57+i.val,by omega⟩
def scalarRegs (i : Fin 25) : Fin 142 := ⟨117+i.val,by omega⟩
def scalarStacks (i : Fin 18) : Fin 123 :=
  if i = 17 then 0 else ⟨105+i.val,by omega⟩

theorem collisionRegs_inj : Function.Injective collisionRegs := Fin.castAdd_injective 75 67
theorem collisionStacks_inj : Function.Injective collisionStacks := Fin.castAdd_injective 57 66
theorem candidateRegs_inj : Function.Injective candidateRegs := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change 75+i.val = 75+j.val at he
  omega
theorem scalarRegs_inj : Function.Injective scalarRegs := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change 117+i.val = 117+j.val at he
  omega
theorem candidateStacks_inj : Function.Injective candidateStacks := by
  intro i j h
  by_cases hi : i = 24 <;> by_cases hj : j = 24
  · rw [hi,hj]
  · have hv := congrArg Fin.val h
    simp [candidateStacks,hi,hj] at hv
    omega
  · have hv := congrArg Fin.val h
    simp [candidateStacks,hi,hj] at hv
    omega
  · apply Fin.ext
    have hv := congrArg Fin.val h
    simp [candidateStacks,hi,hj] at hv
    omega
theorem scalarStacks_inj : Function.Injective scalarStacks := by
  intro i j h
  by_cases hi : i = 17 <;> by_cases hj : j = 17
  · rw [hi,hj]
  · have hv := congrArg Fin.val h
    simp [scalarStacks,hi,hj] at hv <;> omega
  · have hv := congrArg Fin.val h
    simp [scalarStacks,hi,hj] at hv <;> omega
  · apply Fin.ext
    have hv := congrArg Fin.val h
    simp [scalarStacks,hi,hj] at hv <;> omega

def collisionView (a : Data) := projectState collisionRegs collisionStacks a
def candidateView (a : Data) := projectState candidateRegs candidateStacks a
def scalarView (a : Data) := projectState scalarRegs scalarStacks a
def candidateCall : Code := liftCommand RetrievalCandidateTraversal.command 44 24
  candidateRegs candidateStacks
def scalarCall : Code := liftCommand AdviceScalarRecord.command 7 17 scalarRegs scalarStacks
def scalarGate : Code := .ite (candidateRegs 32) (.base .skip) scalarCall
def collisionCall : Code := liftCommand RetrievalCollisionFold.command 55 0
  collisionRegs collisionStacks
def command : Code := .seq scalarGate (.seq candidateCall collisionCall)

theorem candidate_register_frame (a : Data) (b : RetrievalCandidateTraversal.Data) (i : Fin 75) :
    (collisionView (embedState candidateRegs candidateStacks a b)).regs i =
      (collisionView a).regs i := by
  change (embedState candidateRegs candidateStacks a b).regs (collisionRegs i) = a.regs (collisionRegs i)
  apply embedState_register_frame candidateRegs candidateStacks a b (collisionRegs i)
  rintro ⟨j,hj⟩
  have h := congrArg (fun x : Fin 142 => x.val) hj
  change 75+j.val = i.val at h
  omega

theorem candidate_stack_frame (a : Data) (b : RetrievalCandidateTraversal.Data)
    (i : Fin 57) (hi : i ≠ 55) :
    (collisionView (embedState candidateRegs candidateStacks a b)).stacks i =
      (collisionView a).stacks i := by
  change (embedState candidateRegs candidateStacks a b).stacks (collisionStacks i) = a.stacks (collisionStacks i)
  apply embedState_stack_frame candidateRegs candidateStacks a b (collisionStacks i)
  rintro ⟨j,hj⟩
  by_cases h : j = 24
  · subst j
    exact hi (Fin.ext (show i.val = 55 from (congrArg (fun x : Fin 123 => x.val) hj).symm))
  · have hv := congrArg Fin.val hj
    change (candidateStacks j).val = i.val at hv
    simp [candidateStacks,h] at hv
    omega

theorem scalar_register_frame (a : Data) (b : AdviceScalarRecordBridge.Data) (i : Fin 75) :
    (collisionView (embedState scalarRegs scalarStacks a b)).regs i =
      (collisionView a).regs i := by
  change (embedState scalarRegs scalarStacks a b).regs (collisionRegs i) = a.regs (collisionRegs i)
  apply embedState_register_frame scalarRegs scalarStacks a b (collisionRegs i)
  rintro ⟨j,hj⟩
  have h := congrArg (fun x : Fin 142 => x.val) hj
  change 117+j.val = i.val at h
  omega

theorem scalar_stack_frame (a : Data) (b : AdviceScalarRecordBridge.Data)
    (i : Fin 57) (hi : i ≠ 0) :
    (collisionView (embedState scalarRegs scalarStacks a b)).stacks i =
      (collisionView a).stacks i := by
  change (embedState scalarRegs scalarStacks a b).stacks (collisionStacks i) = a.stacks (collisionStacks i)
  apply embedState_stack_frame scalarRegs scalarStacks a b (collisionStacks i)
  rintro ⟨j,hj⟩
  by_cases h : j = 17
  · subst j
    exact hi (Fin.ext (show i.val = 0 from (congrArg (fun x : Fin 123 => x.val) hj).symm))
  · have hv := congrArg Fin.val hj
    change (scalarStacks j).val = i.val at hv
    simp [scalarStacks,h] at hv
    omega

theorem scalar_candidate_frame (a : Data) (b : AdviceScalarRecordBridge.Data) :
    candidateView (embedState scalarRegs scalarStacks a b) = candidateView a := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    have h := congrArg Fin.val hj
    change 117+j.val = 75+i.val at h
    omega
  · funext i
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have h := congrArg Fin.val hj
    change (scalarStacks j).val = (candidateStacks i).val at h
    by_cases hi : i = 24 <;> by_cases hj' : j = 17 <;>
      simp [scalarStacks,candidateStacks,hi,hj'] at h <;> omega

/-- Both branches use the exact same term payload, not merely equivalent
decodings. The scalar is absent when its signed coefficient is zero. -/
theorem scalar_records (W : Nat) (z : Int) :
    SparseScalarRecord.append W z [] = InsertionRecordIterator.records (scalar W z) := by
  by_cases hz : z = 0 <;>
    simp [SparseScalarRecord.append,ScalarTermFrame.payload,InsertionRecordIterator.records,
      scalar,insertTerm,hz]

theorem raw_records (q : Poly) :
    RetrievalFactorFold.records q = RetrievalCollisionFold.records q := rfl

/-- Run the real candidate traversal directly into the collision input
stack. All other collision stacks and registers are preserved. -/
theorem candidate_eval
    (S : Nat) (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (entries : List Candidate)
    (base : RetrievalCandidateTraversal.Data) (suffix : List Bool)
    (v p f : Bool) (a : Data)
    (hstart : candidateView a = RecordPrograms.state RetrievalCandidateTraversal.outer
      base v p f (encodeRecords (entries.map Candidate.payload)++suffix) [])
    (hf : RetrievalCandidateTraversal.frame S s d xs axis remote assignment base)
    (hacc : base.stacks 24 = encodeRecords [])
    (hadm : ∀ t ∈ entries, RetrievalCandidateTraversal.admitted S s d xs axis assignment t) :
    let q := entries.filterMap (RetrievalCandidateTraversal.term s d xs axis remote
      (fun i => assignment[i]!))
    ∃ n b, Eval candidateCall n a b ∧
      n ≤ 4+IndexedRecordTraversal.budget Candidate.payload
        (RetrievalCandidateTraversal.callbackCost S s d xs axis assignment) entries ∧
      (collisionView b).stacks 55 = encodeRecords (RetrievalCollisionFold.records q).reverse ∧
      (collisionView b).regs = (collisionView a).regs ∧
      (∀ i : Fin 57, i ≠ 55 → (collisionView b).stacks i = (collisionView a).stacks i) := by
  obtain ⟨n,next,hn,he,_,hout⟩ :=
    RetrievalCandidateTraversal.typed_traversal_eval S s d xs axis remote assignment entries
      [] base suffix hf hacc hadm v p f
  let out := RecordPrograms.state RetrievalCandidateTraversal.outer next false true false suffix []
  change Eval RetrievalCandidateTraversal.command n _ out at he
  rw [← hstart] at he
  let b := embedState candidateRegs candidateStacks a out
  have hrun := eval_liftCommand_from_state RetrievalCandidateTraversal.command 44 24
    candidateRegs candidateStacks a candidateRegs_inj candidateStacks_inj he
  refine ⟨n+1,b,hrun,by omega,?_,?_,?_⟩
  · change b.stacks (candidateStacks 24) = _
    rw [embedState_stack candidateRegs candidateStacks a out candidateStacks_inj 24]
    change out.stacks 24 = _
    rw [show out.stacks 24 = next.stacks 24 from
      RecordPrograms.state_stack_frame RetrievalCandidateTraversal.outer next
        false true false suffix [] 24 (by decide) (by decide)]
    simpa only [List.append_nil,raw_records] using hout
  · funext i
    exact candidate_register_frame a out i
  · exact candidate_stack_frame a out

/-- Physical local/remote gate: remote factors have no advice scalar.
The remote branch executes only its control test. On the local branch
the canonical scalar is emitted directly onto the collision accumulator. -/
theorem scalar_eval
    (s : Mask) (d B W : Nat) (vs : List Int) (r : Fin 21 → Bool)
    (suffix : List Bool) (v p f remote : Bool) (a : Data)
    (hremote : a.regs (candidateRegs 32) = remote)
    (hl : (hintKeys s.length d).length = vs.length)
    (hmass : AdviceConstant.mass ((hintKeys s.length d).zip vs) ≤ 2^B)
    (hstart : AdviceScalarRecordBridge.adviceView (scalarView a) =
      RecordPrograms.state AdviceTableTraversal.outer
        (AdviceTableTraversal.clean r ⟨0,0⟩ s [] []) v p f
        (encodeRecords (AdviceTableTraversal.records (hintKeys s.length d) vs)++suffix) [])
    (h13 : (scalarView a).stacks 13 = List.replicate W true)
    (h14 : (scalarView a).stacks 14 = []) (h15 : (scalarView a).stacks 15 = [])
    (h16 : (scalarView a).stacks 16 = []) (h17 : (scalarView a).stacks 17 = encodeRecords []) :
    let z := GIR.Linear.constant s d (lookup (hintKeys s.length d) vs)
    let c := if remote then 0 else z
    ∃ n b, Eval scalarGate n a b ∧
      n ≤ (if remote then 1 else 5+((hintKeys s.length d).zip vs).length*
        (42*s.length+60*B+289)+AdviceTableTraversal.finalizerCost B+
        1+AdviceScalarRecordBridge.allowance W z) ∧
      (collisionView b).stacks 0 = encodeRecords (InsertionRecordIterator.records (scalar W c)) ∧
      candidateView b = candidateView a ∧
      (collisionView b).regs = (collisionView a).regs ∧
      (∀ i : Fin 57, i ≠ 0 → (collisionView b).stacks i = (collisionView a).stacks i) := by
  cases remote with
  | true =>
    refine ⟨1,a,Eval.ite_true hremote (Eval.base (.skip a)),by simp,?_,rfl,rfl,?_⟩
    · change (scalarView a).stacks 17 = _
      simpa [scalar,insertTerm,InsertionRecordIterator.records] using h17
    · intros; rfl
  | false =>
    obtain ⟨n,out,he,hn,hout,_,_,_,_,_,_,_⟩ :=
      AdviceScalarRecord.command_eval s d B W vs r suffix hl hmass v p f
        (scalarView a) [] hstart h13 h14 h15 h16 h17
    let b := embedState scalarRegs scalarStacks a out
    have hrun := eval_liftCommand_from_state AdviceScalarRecord.command 7 17
      scalarRegs scalarStacks a scalarRegs_inj scalarStacks_inj he
    refine ⟨n+2,b,Eval.ite_false hremote hrun,?_,?_,scalar_candidate_frame a out,?_,?_⟩
    · simp only [Bool.false_eq_true,ite_false]
      omega
    · change b.stacks (scalarStacks 17) = _
      rw [embedState_stack scalarRegs scalarStacks a out scalarStacks_inj 17]
      simpa only [Bool.false_eq_true,ite_false,scalar_records] using hout
    · funext i
      exact scalar_register_frame a out i
    · exact scalar_stack_frame a out

/-- Readiness is a stack relation. A scalar may change only stack 0,
and the raw collector may change only stack 55, which is outside it. -/
theorem ready_frame (a b : RetrievalCollisionFold.Data) (p : Poly)
    (ha : MeasuredPolynomialProduct.ready [] (RetrievalCollisionFold.rowView a) [])
    (h0 : b.stacks 0 = encodeRecords (InsertionRecordIterator.records p))
    (hf : ∀ i : Fin 57, i ≠ 0 → i ≠ 55 → b.stacks i = a.stacks i) :
    MeasuredPolynomialProduct.ready [] (RetrievalCollisionFold.rowView b) p := by
  rcases ha with ⟨⟨_,h10,hlo,h36,hhi⟩,h35,h24,h46,h47,h48,h49,h50⟩
  have keep (i : Fin 52) (hi : i ≠ 0) :
      (RetrievalCollisionFold.rowView b).stacks i =
        (RetrievalCollisionFold.rowView a).stacks i := by
    change b.stacks (Fin.castAdd 5 i) = a.stacks (Fin.castAdd 5 i)
    apply hf
    · intro h
      exact hi (Fin.ext (show i.val = 0 from congrArg (fun x : Fin 57 => x.val) h))
    · intro h
      have hv := congrArg Fin.val h
      change i.val = 55 at hv
      omega
  have pairKeep (i : Fin 46) (hi : i ≠ 0) :
      (PairReplay.view (RetrievalCollisionFold.rowView b)).stacks i =
        (PairReplay.view (RetrievalCollisionFold.rowView a)).stacks i := by
    apply keep
    intro h
    exact hi (Fin.ext (show i.val = 0 from congrArg (fun x : Fin 52 => x.val) h))
  refine ⟨⟨h0,(pairKeep 10 (by decide)).trans h10,?_,
    (pairKeep 36 (by decide)).trans h36,?_⟩,
    (keep 35 (by decide)).trans h35,(keep 24 (by decide)).trans h24,
    (keep 46 (by decide)).trans h46,(keep 47 (by decide)).trans h47,
    (keep 48 (by decide)).trans h48,(keep 49 (by decide)).trans h49,
    (keep 50 (by decide)).trans h50⟩
  · intro i hi h0' h10'
    exact (pairKeep i h0').trans (hlo i hi h0' h10')
  · intro i hi h24' h35' h36'
    have hne : i ≠ 0 := by intro h; subst i; contradiction
    exact (pairKeep i hne).trans (hhi i hi h24' h35' h36')


/-- Single resource expression for the three physical stages, including
both lifted calls and the scalar gate. Reused unchanged at the packet
boundary so no second independently maintained cost formula is needed. -/
def factorAllowance (S W D B d : Nat) (s : Mask) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (entries : List Candidate) (vs : List Int)
    (z : Int) (q : Poly) : Nat :=
  (if remote then 1 else 5+((hintKeys s.length d).zip vs).length*
    (42*s.length+60*B+289)+AdviceTableTraversal.finalizerCost B+
    1+AdviceScalarRecordBridge.allowance W z) +
    (4+IndexedRecordTraversal.budget Candidate.payload
      (RetrievalCandidateTraversal.callbackCost S s d xs axis assignment) entries) +
    (10*(encodeRecords (RetrievalCollisionFold.records q)).length+4+
      SignedAccumulationRuntime.allowance W D B q.length)

/-- Composition on actual preloaded archives. There are no intermediate
callback or execution hypotheses. Admission still includes the serialized
input correspondence, a uniform scratch budget, bounded keys, and total
signed mass; the caller must discharge these from its prepared input. -/
theorem command_eval
    (S W D B d : Nat) (s : Mask) (xs : List Nat) (axis : Nat)
    (remote : Bool) (assignment : List Bool) (entries : List Candidate)
    (vs : List Int) (r : Fin 21 → Bool)
    (base : RetrievalCandidateTraversal.Data) (candidateSuffix adviceSuffix : List Bool)
    (v pr f av ap af : Bool) (a : Data)
    (hstart : candidateView a = RecordPrograms.state RetrievalCandidateTraversal.outer
      base v pr f (encodeRecords (entries.map Candidate.payload)++candidateSuffix) [])
    (hf : RetrievalCandidateTraversal.frame S s d xs axis remote assignment base)
    (hacc : base.stacks 24 = encodeRecords [])
    (hadm : ∀ t ∈ entries, RetrievalCandidateTraversal.admitted S s d xs axis assignment t)
    (hl : (hintKeys s.length d).length = vs.length)
    (hadviceMass : AdviceConstant.mass ((hintKeys s.length d).zip vs) ≤ 2^B)
    (hadvice : AdviceScalarRecordBridge.adviceView (scalarView a) =
      RecordPrograms.state AdviceTableTraversal.outer
        (AdviceTableTraversal.clean r ⟨0,0⟩ s [] []) av ap af
        (encodeRecords (AdviceTableTraversal.records (hintKeys s.length d) vs)++adviceSuffix) [])
    (h13 : (scalarView a).stacks 13 = List.replicate W true)
    (h14 : (scalarView a).stacks 14 = []) (h15 : (scalarView a).stacks 15 = [])
    (h16 : (scalarView a).stacks 16 = [])
    (hbase : MeasuredPolynomialProduct.ready [] (RetrievalCollisionFold.rowView (collisionView a)) [])
    (h52 : (collisionView a).stacks 52 = List.replicate W true)
    (h53 : (collisionView a).stacks 53 = []) (h54 : (collisionView a).stacks 54 = [])
    (h56 : (collisionView a).stacks 56 = [])
    (h65 : (collisionView a).regs 65 = false)
    (h66 : (collisionView a).regs 66 = true)
    (h67 : (collisionView a).regs 67 = false)
    (hp : KeysWithin (BoundedKey W D)
      (scalar W (if remote then 0 else GIR.Linear.constant s d (lookup (hintKeys s.length d) vs))))
    (hnodup : (keys (scalar W (if remote then 0 else GIR.Linear.constant s d
      (lookup (hintKeys s.length d) vs)))).Nodup)
    (hq : KeysWithin (BoundedKey W D)
      (entries.filterMap (RetrievalCandidateTraversal.term s d xs axis remote
        (fun i => assignment[i]!))))
    (hm : coefficientMass (scalar W (if remote then 0 else GIR.Linear.constant s d
      (lookup (hintKeys s.length d) vs))) +
      coefficientMass (entries.filterMap (RetrievalCandidateTraversal.term s d xs axis remote
        (fun i => assignment[i]!))) ≤ 2^B) :
    let z := GIR.Linear.constant s d (lookup (hintKeys s.length d) vs)
    let p := scalar W (if remote then 0 else z)
    let q := entries.filterMap (RetrievalCandidateTraversal.term s d xs axis remote
      (fun i => assignment[i]!))
    ∃ n b next, Eval command n a b ∧
      n ≤ factorAllowance S W D B d s xs axis remote assignment entries vs z q ∧
      MeasuredPolynomialProduct.ready q next (add p q) ∧
      RetrievalCollisionFold.rowView (collisionView b) =
        RecordPrograms.state PairReplay.outer next false true false ((collisionView a).stacks 51) [] ∧
      (collisionView b).stacks 52 = (collisionView a).stacks 52 ∧
      (collisionView b).stacks 53 = [] ∧ (collisionView b).stacks 54 = [] ∧
      (collisionView b).stacks 55 = [] ∧ (collisionView b).stacks 56 = [] := by
  let z := GIR.Linear.constant s d (lookup (hintKeys s.length d) vs)
  let p := scalar W (if remote then 0 else z)
  let q := entries.filterMap (RetrievalCandidateTraversal.term s d xs axis remote
    (fun i => assignment[i]!))
  have hremote : a.regs (candidateRegs 32) = remote := by
    change (candidateView a).regs 32 = remote
    rw [hstart]
    exact (RecordPrograms.state_register_frame RetrievalCandidateTraversal.outer base v pr f
      (encodeRecords (entries.map Candidate.payload)++candidateSuffix) [] 32
      (by decide) (by decide) (by decide)).trans hf.2.2.2.2.2.2.1
  have h17 : (scalarView a).stacks 17 = encodeRecords [] := hbase.1.1
  obtain ⟨n,c,hc,hn,hc0,hcv,hcr,hcs⟩ :=
    scalar_eval s d B W vs r adviceSuffix av ap af remote a hremote hl hadviceMass
      hadvice h13 h14 h15 h16 h17
  obtain ⟨m,e,he,hm',he55,her,hes⟩ :=
    candidate_eval S s d xs axis remote assignment entries base candidateSuffix
      v pr f c (hcv.trans hstart) hf hacc hadm
  have he0 : (collisionView e).stacks 0 = encodeRecords (InsertionRecordIterator.records p) :=
    (hes 0 (by decide)).trans hc0
  have hframe (i : Fin 57) (hi : i ≠ 0) (hj : i ≠ 55) :
      (collisionView e).stacks i = (collisionView a).stacks i :=
    (hes i hj).trans (hcs i hi)
  have hreg : (collisionView e).regs = (collisionView a).regs := her.trans hcr
  have hready := ready_frame (collisionView a) (collisionView e) p hbase he0 hframe
  obtain ⟨k,out,next,hk,hbound,hnext,hrow,hout52,hout53,hout54,hout55,hout56⟩ :=
    RetrievalCollisionFold.command_eval W D B p q (collisionView e) hready he55
      ((hframe 54 (by decide) (by decide)).trans h54)
      ((hframe 56 (by decide) (by decide)).trans h56)
      ((hframe 52 (by decide) (by decide)).trans h52)
      ((hframe 53 (by decide) (by decide)).trans h53)
      ((congrFun hreg 65).trans h65)
      ((congrFun hreg 66).trans h66)
      ((congrFun hreg 67).trans h67) hp hnodup hq hm
  let b := embedState collisionRegs collisionStacks e out
  have hb := eval_liftCommand_from_state RetrievalCollisionFold.command 55 0
    collisionRegs collisionStacks e collisionRegs_inj collisionStacks_inj hk
  have hv : collisionView b = out :=
    projectState_embed collisionRegs collisionStacks e out collisionRegs_inj collisionStacks_inj
  refine ⟨n+(m+(k+1)),b,next,hc.seq (he.seq hb),?_,hnext,?_,?_,?_,?_,?_,?_⟩
  · unfold factorAllowance
    dsimp [q] at hbound
    omega
  · rw [hv,hrow,hframe 51 (by decide) (by decide)]
  · rw [hv,hout52,hframe 52 (by decide) (by decide)]
  · rw [hv,hout53]
  · rw [hv,hout54]
  · rw [hv,hout55]
  · rw [hv,hout56]

/-- Instantiation of the mathematical factor expression: the collector
contains each original occupied-slot term and the advice scalar is present
only for the local side. The collision fold computes the exact sparse list,
not a permutation or a value only at the all-ones evaluation point. -/
theorem prepared_factor_value (p : Prepared) (eta : Hints) (axis : Nat)
    (remote : Bool) (i : Incidence) (assignment : List Bool) (s : Slot) (b : List Slot)
    (hmask : i.mask = s.mask)
    (hterms : i.terms = occupiedTerms p.placement p.d b s)
    (hkeys : p.keys = hintKeys s.mask.length p.d) :
    let z := GIR.Linear.constant s.mask p.d
      (lookup (hintKeys s.mask.length p.d) eta[i.copy]!)
    let q := (RetrievalCandidateTraversal.candidates p.placement b).filterMap
      (RetrievalCandidateTraversal.term s.mask p.d p.placement.predicates[s.edge.1]!
        axis remote (fun j => assignment[j]!))
    add (scalar (2*p.placement.k) (if remote then 0 else z)) q =
      linearPart p eta axis remote i (fun j => assignment[j]!) := by
  dsimp only
  rw [RetrievalCandidateTraversal.candidates_terms]
  rw [RetrievalFactorFold.occupied_linearPart_exact p eta axis remote i _ s b hterms]
  rw [hmask,hkeys]

#print axioms command_eval
#print axioms prepared_factor_value

#print axioms candidate_eval
#print axioms scalar_eval
#print axioms ready_frame
end GIR.Complexity.RetrievalFactorProducer
