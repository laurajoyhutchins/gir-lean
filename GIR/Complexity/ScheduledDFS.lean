import GIR.Complexity.UniformTerminalDensity
import GIR.Complexity.Operational

/-! D01: the sharp visit bound for the same measured native DFS loop
that returns the exact count. The normalized initial frame and a real
leaf command's contract remain explicit. No reference traversal or
precomputed visit count enters the executable. -/
namespace GIR.Complexity.ScheduledDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSProgram SparseDFSRefinement DFSVisit

/-- Sum the four actual native loop space obligations. The leaf may need
a larger bound; no space assumption about the leaf is discharged here. -/
def outerSpace (n clauses thresholdLength : Nat) : Nat :=
  let B := SparseCountProgram.formulaBound n 3
  let P := SparseDFSBoundarySpace.frontierBound B (clauses * 3)
  (n + 1 + P + 11 * B + 13) +
  ((SparsePriorityProgram.Selector.selectorCoefficient 3 + 24) *
    (B + thresholdLength + 1)^4) +
  (P + (n + 1) + 620001 * (4 * B + 3)^2) +
  100 * (n + 1)

/-- Terminal admission is attached to the actual raw physical formula,
not a separately chosen canonical serialization of its finite set. -/
theorem terminal_density :
    ∃ C : Nat, ∀ n (F : RawCNF n), Valid 3 F →
      SparsePriority.select (ExecCNF.formulaSet F) (scheduleThreshold n) = none →
      (GIR.Reduction.reduce n (GIR.Sparsification.toGIR F)).n ≤
        C * (scheduleScale n)^4 * n := by
  obtain ⟨C, hC⟩ := uniform_terminal_density
  exact ⟨C, fun n F hv ht =>
    hC n F hv.literal_nodup hv.clause_nodup hv.width ht⟩

/-- One measured loop, with its actual transition history and sharp
reciprocal-rate visit bound. The threshold word must be the output of
the scheduled parameter setup, not an arbitrary rate-dependent oracle.
The four structural space premises of normalized_loop are replaced by
one explicit numerical allowance. -/
theorem execution {n : Nat} (F : RawCNF n)
    (threshold : List Bool) (leaf : Code) (d : Data)
    (leafTime parameterBound bound : Nat)
    (hwidth : ∀ C ∈ F, C.length ≤ 3)
    (hthreshold : BinaryArithmetic.toNat threshold = scheduleThreshold n)
    (hb : Boundary threshold
      ⟨[⟨ExecCNF.normalize SAT.Literal.negate F, 0⟩], 0⟩ d)
    (hdimension : BinaryArithmetic.toNat (d.stacks 264) =
      4 * BinaryArithmetic.toNat threshold ^ (3 - 1))
    (hambient : BinaryArithmetic.toNat (d.stacks 267) = n)
    (hparameterLength : (d.stacks 264).length ≤ parameterBound)
    (hambientLength : (d.stacks 267).length ≤ n + 1)
    (hbound : ∀ i, (d.stacks i).length ≤ bound)
    (houter : outerSpace n F.length threshold.length ≤ bound)
    (hleaf : LeafContract (n := n) 3 threshold parameterBound leaf leafTime bound) :
    ∃ visits t e, t ≤ visits *
        (visitTime 3 n (SparseCountProgram.formulaBound n 3)
          threshold.length leafTime bound + 1) + 1 ∧
      BoundedEval (loop 3 leaf) t d e bound ∧
      Boundary (n := n) threshold ⟨[], rawCount F⟩ e ∧
      Transitions 3 (scheduleThreshold n) visits
        ⟨[⟨ExecCNF.normalize SAT.Literal.negate F, 0⟩], 0⟩ ⟨[], rawCount F⟩ ∧
      (visits : ℝ) ≤
        ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
        (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  have hM : 2 ≤ BinaryArithmetic.toNat threshold :=
    hthreshold.symm ▸ scheduleThreshold_ge n
  simp only [outerSpace] at houter
  obtain ⟨visits, t, e, ht, he, hfinal, htrace⟩ :=
    DFSNative.normalized_loop 3 threshold leaf F d leafTime parameterBound bound
      (by decide) hM hwidth hb hdimension hambient hparameterLength hambientLength
      hbound (by omega) (by omega) (by omega) (by omega) hleaf
  rw [hthreshold] at htrace
  have hs : 0 < scheduleScale n := by have := scheduleScale_ge n; omega
  have hv := Valid.normalize F hwidth
  have hsharp := DFSCompletedTree.completed_visits_reciprocal
    3 (scheduleScale n) (by decide) hs hv htrace
  exact ⟨visits, t, e, ht, he, hfinal, htrace, hsharp⟩


/-- The existing startup instructions, not a proof-only initialized frontier. -/
def startup : Code :=
  .seq startFrontier (.seq startTotal testPending)

/-- Establish the exact loop boundary starting from the physically loaded
normalized body. The retained original input, ambient dimension, and
parameter bank are preserved; production of those input words is separate. -/
theorem startup_execution {n : Nat} (F : RawCNF n) (threshold : List Bool)
    (d : Data)
    (hbody : d.stacks 265 = SparseCountProgram.encodeBody F)
    (hheader : d.stacks 258 = Encoding.encodeNat n)
    (hthreshold : d.stacks 259 = threshold)
    (hpending : d.stacks 257 = [])
    (htotal : d.stacks 260 = [])
    (hleft : d.stacks 261 = [])
    (hright : d.stacks 262 = [])
    (hleaf : d.stacks 263 = [])
    (hlow : ∀ i, i.val < 256 → d.stacks i = []) :
    ∃ e, BoundedEval startup (8 * (SparseCountProgram.encodeBody F).length + 16)
      d e (stackBits d.stacks + 8 * (SparseCountProgram.encodeBody F).length + 16) ∧
      Boundary threshold ⟨[⟨F, 0⟩], 0⟩ e ∧
      (∀ i, i ∈ ([256, 264, 266, 267] : List (Fin 1220)) →
        e.stacks i = d.stacks i) := by
  let body := SparseCountProgram.encodeBody F
  let a := SparseFrontierProgram.state (d.regs 0) (d.regs 1) (d.regs 2)
    body (Encoding.encodeNat n) [] []
  let b := SparseFrontierProgram.state true false (d.regs 2)
    [] (Encoding.encodeNat n) (Encoding.encodeList id [body]) []
  have hinput : embedState (registers 3 (by decide)) frontierStack d a = d := by
    apply embedState_eq_of_ports _ _ d d a (registers 3 (by decide)).injective
      frontierStack.injective
    · intro i
      fin_cases i <;> rfl
    · intro i hi
      rfl
    · intro i
      fin_cases i
      · exact hbody
      · exact hheader
      · exact hpending
      · exact hlow 23 (by decide)
    · intro i hi
      rfl
  let m := embedState (registers 3 (by decide)) frontierStack d b
  have hstart : Eval startFrontier (8 * body.length + 13) d m := by
    have he := eval_call_lifted SparseFrontierProgram.initFrontierProgram
      (registers 3 (by decide)) frontierStack d
      (registers 3 (by decide)).injective frontierStack.injective
      (SparseFrontierProgram.initFrontier_trace body (Encoding.encodeNat n)
        (d.regs 0) (d.regs 1) (d.regs 2))
    rw [show embedState (registers 3 (by decide)) frontierStack d a = d from hinput] at he
    exact he
  have hout (i : Fin 4) : m.stacks (frontierStack i) = b.stacks i :=
    embedState_stack _ _ _ _ frontierStack.injective i
  have hframe (i : Fin 1220) (hc : i ≠ 265) (hp : i ≠ 257) :
      m.stacks i = d.stacks i := by
    by_cases hi : ∃ j, frontierStack j = i
    · obtain ⟨j, rfl⟩ := hi
      fin_cases j
      · exact (hc rfl).elim
      · exact (hout 1).trans hheader.symm
      · exact (hp rfl).elim
      · exact (hout 3).trans (hlow 23 (by decide)).symm
    · exact embedState_stack_frame _ _ _ _ i hi
  let q : Data :=
    ⟨Function.update m.regs 0 false, Function.update m.stacks 260 [false]⟩
  have hz : Eval startTotal 2 m q :=
    startTotal_eval m ((hframe 260 (by decide) (by decide)).trans htotal)
  have hqPending : q.stacks 257 = true :: (Encoding.frame body ++ [false]) := by
    change Function.update m.stacks 260 [false] 257 = _
    rw [Function.update_of_ne (by decide : (257 : Fin 1220) ≠ 260)]
    exact (hout 2).trans (by rfl)
  obtain ⟨e, he, hflag, hstacks⟩ :=
    testPending_tag q true (Encoding.frame body ++ [false]) hqPending
  have hrun : Eval startup (8 * body.length + 16) d e := by
    have h := hstart.seq (hz.seq he)
    simpa only [startup, Nat.add_assoc] using h
  have heframe (i : Fin 1220) (hc : i ≠ 265) (hp : i ≠ 257) (ht : i ≠ 260) :
      e.stacks i = d.stacks i := by
    rw [hstacks]
    change Function.update m.stacks 260 [false] i = _
    rw [Function.update_of_ne ht]
    exact hframe i hc hp
  refine ⟨e, ⟨hrun, ?_⟩, ?_, ?_⟩
  · intro t c ht htrace i
    have hbits := trace_dataBits (compiled startup 256 256) htrace
    have hi : (c.stacks i).length ≤ stackBits c.stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((c.stacks j).length))
        (Finset.mem_univ i)
    change stackBits c.stacks ≤ stackBits d.stacks + t at hbits
    exact hi.trans (hbits.trans (Nat.add_le_add_left ht _))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstacks, hqPending]
      rfl
    · exact (heframe 258 (by decide) (by decide) (by decide)).trans hheader
    · exact (heframe 259 (by decide) (by decide) (by decide)).trans hthreshold
    · rw [hstacks]
      change Function.update m.stacks 260 [false] 260 = _
      rw [Function.update_self]
      rfl
    · exact (heframe 261 (by decide) (by decide) (by decide)).trans hleft
    · exact (heframe 262 (by decide) (by decide) (by decide)).trans hright
    · exact (heframe 263 (by decide) (by decide) (by decide)).trans hleaf
    · rw [hstacks]
      change Function.update m.stacks 260 [false] 265 = _
      rw [Function.update_of_ne (by decide : (265 : Fin 1220) ≠ 260)]
      exact hout 0
    · intro i hi
      rw [heframe i (by intro h; subst i; omega)
        (by intro h; subst i; omega) (by intro h; subst i; omega)]
      exact hlow i hi
    · exact hflag
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    all_goals exact heframe _ (by decide) (by decide) (by decide)

#print axioms startup_execution

#print axioms terminal_density
#print axioms execution
end GIR.Complexity.ScheduledDFS
