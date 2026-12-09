import GIR.Complexity.Machine.RawInputDFS
import GIR.Complexity.Machine.OccurrenceReductionMachine
import GIR.SAT.Sparsification.CountTransport
import OAI.Algorithms.SubexponentialSAT.RegisterResetProgram

/-! Native DFS leaf input routing. The ambient header and raw body are
copied by finite commands. The reducer is called in a disjoint low bank;
its output is not reconstructed or re-encoded by a semantic oracle.
All bounds are local to touched ports, not total DFS frontier storage. -/
namespace GIR.Complexity.LeafReduction
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSProgram DFSVisit

/-- Generic native leaf call with a proof of local prefix space and a
separate unchanged caller-frame bound. -/
theorem lifted_call {r s l t bound : Nat}
    (p : Program r s l) (reg : Fin r ↪ Fin 80) (ports : Fin s ↪ Fin 1220)
    (d : Data) (b : StructuredProgram.State r s)
    (ht : Trace p t ((projectState reg ports d).withPC (some p.entry)) (b.withPC none))
    (hlocal : ∀ j q, j ≤ t →
      Trace p j ((projectState reg ports d).withPC (some p.entry)) q →
      ∀ i, (q.stacks i).length ≤ bound)
    (hframe : ∀ i, (d.stacks i).length ≤ bound) :
    BoundedEval (.call (ProgramLinking.liftProgram p reg ports)) t d
      (embedState reg ports d b) bound := by
  have he := eval_call_from_state p reg ports d reg.injective ports.injective ht
  refine ⟨he,?_⟩
  have hs := StructuredSpace.liftProgram_stack_bound p reg ports
    (d.withPC none) reg.injective ports.injective ht hlocal hframe
  have hs' := eval_call_lifted p reg ports d reg.injective ports.injective ht
  cases hs' with
  | call routine htrace =>
    have htrace' := htrace
    rw [embedState_project reg ports d reg.injective ports.injective] at htrace'
    apply StructuredSpace.call_stack_bound (ProgramLinking.liftProgram p reg ports)
      (compiled (.call (ProgramLinking.liftProgram p reg ports)) 256 256)
      (siteAddress (.call (ProgramLinking.liftProgram p reg ports)))
      (exitAddress (.call (ProgramLinking.liftProgram p reg ports)))
      (compiled_site (.call (ProgramLinking.liftProgram p reg ports)) 256 256) htrace'
    simpa [ProgramLinking.embedCfg, ProgramLinking.relocatePc, embedState,
      StructuredProgram.State.withPC, embedState_project reg ports d reg.injective ports.injective]
      using hs

def copyAt (ports : Fin 3 ↪ Fin 1220) : Code :=
  .call (ProgramLinking.liftProgram (StackRoutines.copyProgram (0 : Fin 3) 1 2
    (0 : Fin 2) 1) (registers 2 (by decide)) ports)

/-- Actual copy, charging only the source word and its own scratch.
In particular, a large preserved pending frontier does not increase
the local prefix-space requirement. -/
theorem copyAt_execution (ports : Fin 3 ↪ Fin 1220) (d : Data) (bound : Nat)
    (h1 : d.stacks (ports 1) = []) (h2 : d.stacks (ports 2) = [])
    (hbound : ∀ i, (d.stacks i).length ≤ bound)
    (hroom : 8*(d.stacks (ports 0)).length+5 ≤ bound) :
    ∃ e, BoundedEval (copyAt ports) (7*(d.stacks (ports 0)).length+5) d e bound ∧
      e.stacks (ports 1) = d.stacks (ports 0) ∧
      (∀ i, i ≠ ports 1 → e.stacks i = d.stacks i) := by
  let reg := registers 2 (by decide)
  let a := projectState reg ports d
  let p := StackRoutines.copyProgram (0 : Fin 3) 1 2 (0 : Fin 2) 1
  let b : StructuredProgram.State 2 3 :=
    ⟨readRegs a.regs 0 1 none, StackRoutines.copyStacks 0 1 a.stacks⟩
  have ht : Trace p (7*(d.stacks (ports 0)).length+5)
      (a.withPC (some p.entry)) (b.withPC none) :=
    ListRegisterProgram.copy_run 0 1 2 0 1 (by decide) (by decide) (by decide) (by decide)
      a.regs a.stacks h2
  have hbits : dataBits (a.withPC (some p.entry)) = (d.stacks (ports 0)).length := by
    change stackBits a.stacks = _
    simp [stackBits, Fin.sum_univ_succ, a, projectState, h1,h2]
  have hlocal : ∀ j q, j ≤ 7*(d.stacks (ports 0)).length+5 →
      Trace p j (a.withPC (some p.entry)) q → ∀ i, (q.stacks i).length ≤ bound := by
    intro j q hj hq i
    have h := StructuredSpace.local_stack_bound p hbits.le j q hj hq i
    exact h.trans (by omega)
  let e := embedState reg ports d b
  refine ⟨e,lifted_call p reg ports d b ht hlocal hbound,?_,?_⟩
  · rw [show e.stacks (ports 1) = b.stacks 1 from embedState_stack reg ports d b ports.injective 1]
    simp [b, StackRoutines.copyStacks_dst, a, projectState, h1]
  · intro i hi
    by_cases hex : ∃ j, ports j = i
    · obtain ⟨j,rfl⟩ := hex
      rw [show e.stacks (ports j) = b.stacks j from embedState_stack reg ports d b ports.injective j]
      have hj : j ≠ 1 := fun h => hi (congrArg ports h)
      exact StackRoutines.copyStacks_frame 0 1 j a.stacks hj
    · exact embedState_stack_frame reg ports d b i hex

def reducerPorts : Fin 32 ↪ Fin 1220 where
  toFun i := ⟨i.val+64,by omega⟩
  inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; omega

def bodyPorts : Fin 3 ↪ Fin 1220 where
  toFun := ![265,71,63]
  inj' := by decide

def headerPorts : Fin 3 ↪ Fin 1220 where
  toFun := ![258,75,63]
  inj' := by decide

def reducerLocal : Cmd 12 32 :=
  .seq RegisterResetProgram.all OccurrenceReductionMachine.command

def reducerProgram := compiled reducerLocal 7 31

def runReducer : Code :=
  .call (ProgramLinking.liftProgram reducerProgram (registers 12 (by decide)) reducerPorts)

def command : Code := .seq (copyAt bodyPorts) (.seq (copyAt headerPorts) runReducer)

def inputLength {n : Nat} (F : RawCNF n) : Nat :=
  (Encoding.encodeNat n).length + (SparseCountProgram.encodeBody F).length

def allowance {n : Nat} (F : RawCNF n) : Nat :=
  3000*(inputLength F+1)^4 + 7*inputLength F+23

/-- The native body is literally the reducer's input serialization,
including its empty rows and literal ordering. -/
theorem rawBody_eq {n : Nat} (F : RawCNF n) :
    SparseCountProgram.encodeBody F = Encoding.encodeList OccurrenceProducer.rawRow F := by
  have hrow (row : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) :
      Encoding.encodeList Encoding.encodeNat (row.map Encoding.literalCode) =
        OccurrenceProducer.rawRow row := by
    induction row with
    | nil => rfl
    | cons l row ih =>
      change true :: (Encoding.frame (Encoding.encodeNat (Encoding.literalCode l)) ++ _) = _
      rw [ih]
      rfl
  induction F with
  | nil => rfl
  | cons row F ih =>
    change true :: (Encoding.frame
      (Encoding.encodeList Encoding.encodeNat (row.map Encoding.literalCode)) ++
      SparseCountProgram.encodeBody F) = _
    rw [hrow,ih]
    rfl

/-- The actual native leaf input is reduced in a separate bank, with
all high ports preserved. The resulting three ports are the physical
formula, used-variable markers, and double-unary occurrence count. -/
theorem execution {n : Nat} (F : RawCNF n) (d : Data) (bound : Nat)
    (hbody : d.stacks 265 = SparseCountProgram.encodeBody F)
    (hheader : d.stacks 258 = Encoding.encodeNat n)
    (hlow : ∀ i, i.val < 256 → d.stacks i = [])
    (hbound : ∀ i, (d.stacks i).length ≤ bound)
    (hroom : inputLength F+allowance F ≤ bound) :
    ∃ t e, t ≤ allowance F ∧ BoundedEval command t d e bound ∧
      e.stacks 95 = OccurrenceReductionMachine.encodeFormula
        (GIR.SAT.Occurrence.reduce n (GIR.SAT.Sparsification.toGIR F)).formula ∧
      e.stacks 86 = UnusedHeaderBoundary.markers n (GIR.SAT.Sparsification.toGIR F)++[false] ∧
      e.stacks 66 = List.replicate
        (2*(GIR.SAT.Occurrence.reduce n (GIR.SAT.Sparsification.toGIR F)).n) true ∧
      (∀ i, 256 ≤ i.val → e.stacks i = d.stacks i) := by
  have hroom1 : 8*(d.stacks 265).length+5 ≤ bound := by
    rw [hbody]
    unfold inputLength allowance at hroom
    omega
  obtain ⟨a,ha,ha71,haf⟩ := copyAt_execution bodyPorts d bound
    (hlow 71 (by decide)) (hlow 63 (by decide)) hbound hroom1
  have ha258 : a.stacks 258 = Encoding.encodeNat n :=
    (haf 258 (by decide)).trans hheader
  have hroom2 : 8*(a.stacks 258).length+5 ≤ bound := by
    rw [ha258]
    unfold inputLength allowance at hroom
    omega
  obtain ⟨b,hb,hb75,hbf⟩ := copyAt_execution headerPorts a bound
    ((haf 75 (by decide)).trans (hlow 75 (by decide)))
    ((haf 63 (by decide)).trans (hlow 63 (by decide))) ha.final_bound hroom2
  let reg := registers 12 (by decide)
  let p := projectState reg reducerPorts b
  let L := inputLength F
  let start := OccurrenceReductionMachine.inputState n (Encoding.encodeList OccurrenceProducer.rawRow F)
  have hstart : RegisterResetProgram.zeroed p = start := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      change b.stacks (reducerPorts i) = _
      by_cases h7 : i = 7
      · subst i
        exact (hbf 71 (by decide)).trans (ha71.trans (hbody.trans (rawBody_eq F)))
      by_cases h11 : i = 11
      · subst i
        exact hb75.trans ha258
      have hne71 : reducerPorts i ≠ 71 := by
        intro h; apply h7; apply Fin.ext; have := congrArg Fin.val h; omega
      have hne75 : reducerPorts i ≠ 75 := by
        intro h; apply h11; apply Fin.ext; have := congrArg Fin.val h; omega
      have hlow' : (reducerPorts i).val < 256 := by
        change i.val+64 < 256
        omega
      simpa [start,OccurrenceReductionMachine.inputState,h7,h11] using
        (hbf _ hne75).trans ((haf _ hne71).trans (hlow _ hlow'))
  obtain ⟨u,out,hu,he,hout,hmarkers,hdim,_⟩ :=
    OccurrenceReductionMachine.reduction_execution F
  have hreducer : Eval reducerLocal (12+u) p out := by
    have h := RegisterResetProgram.all_eval p
    rw [hstart] at h
    exact h.seq he
  have htrace := compiled_halt_trace hreducer 7 31
  have hbits : dataBits (p.withPC (some reducerProgram.entry)) = L := by
    change stackBits p.stacks = _
    have hh : p.stacks = start.stacks :=
      congrArg StructuredProgram.State.stacks hstart
    rw [hh]
    unfold stackBits
    have hs (j : Fin 32) : (start.stacks j).length =
      (if j = 7 then (Encoding.encodeList OccurrenceProducer.rawRow F).length else 0)+
      (if j = 11 then (Encoding.encodeNat n).length else 0) := by
      by_cases h7 : j = 7
      · subst j; simp [start,OccurrenceReductionMachine.inputState]
      by_cases h11 : j = 11
      · subst j; simp [start,OccurrenceReductionMachine.inputState]
      simp [start,OccurrenceReductionMachine.inputState,h7,h11]
    simp only [hs,Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq',L,inputLength,rawBody_eq,Nat.add_comm]
  have hu' : u ≤ 3000*(L+1)^4 := by
    simpa [L,inputLength,rawBody_eq] using hu
  have hlocal : ∀ j q, j ≤ 12+u+1 →
      Trace reducerProgram j (p.withPC (some reducerProgram.entry)) q →
      ∀ i, (q.stacks i).length ≤ bound := by
    intro j q hj hq i
    have h := StructuredSpace.local_stack_bound reducerProgram hbits.le j q hj hq i
    have hr : L+(12+u+1) ≤ bound := by
      unfold allowance at hroom
      change L+(3000*(L+1)^4+7*L+23) ≤ bound at hroom
      omega
    exact h.trans hr
  let e := embedState reg reducerPorts b out
  have hrun : BoundedEval runReducer (12+u+1) b e bound :=
    lifted_call reducerProgram reg reducerPorts b out htrace hlocal hb.final_bound
  refine ⟨_,e,?_,ha.seq (hb.seq hrun),?_,?_,?_,?_⟩
  · rw [hbody,ha258]
    unfold allowance
    change 7*(SparseCountProgram.encodeBody F).length+5+
      (7*(Encoding.encodeNat n).length+5+(12+u+1)) ≤
      3000*(L+1)^4+7*L+23
    unfold L inputLength at *
    omega
  · exact (embedState_stack reg reducerPorts b out reducerPorts.injective 31).trans hout
  · exact (embedState_stack reg reducerPorts b out reducerPorts.injective 22).trans hmarkers
  · exact (embedState_stack reg reducerPorts b out reducerPorts.injective 2).trans hdim
  · intro i hi
    have hn : ¬ ∃ j, reducerPorts j = i := by
      rintro ⟨j,rfl⟩
      change 256 ≤ j.val+64 at hi
      omega
    have h71 : i ≠ 71 := by intro h; subst i; omega
    have h75 : i ≠ 75 := by intro h; subst i; omega
    exact (embedState_stack_frame reg reducerPorts b out i hn).trans
      ((hbf i h75).trans (haf i h71))

#print axioms lifted_call
#print axioms copyAt_execution
#print axioms rawBody_eq
#print axioms execution
end GIR.Complexity.LeafReduction
