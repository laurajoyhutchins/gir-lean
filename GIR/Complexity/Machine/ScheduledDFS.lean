import GIR.Complexity.Asymptotics.DFSResourceArithmetic
import GIR.Complexity.Composition.UniformTerminalDensity
import GIR.Complexity.Composition.VendoredOperationalContracts
import OAI.Algorithms.SubexponentialSAT.SubexpNormalizationProgram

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
      (GIR.SAT.Occurrence.reduce n (GIR.SAT.Sparsification.toGIR F)).n ≤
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
      ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩ d)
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
        ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩ ⟨[], rawCount F⟩ ∧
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
    have hle := hi.trans hbits
    omega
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


/-- Export the canonical count to the external ABI port. Retained input
is actually cleared and the count is actually copied. The allowance is
independent of the number of DFS visits. -/
theorem export_execution {n : Nat} (F : RawCNF n) (threshold : List Bool)
    (d : Data) (bound : Nat)
    (hb : Boundary (n := n) threshold ⟨[], rawCount F⟩ d)
    (hbound : ∀ i, (d.stacks i).length ≤ bound) :
    ∃ t e, t ≤ 2 * bound + 7 * (n + 1) + 11 ∧
      BoundedEval exportCount t d e (1224 * bound + 7 * n + 19) ∧
      e.stacks 256 = binaryNat (rawCount F) := by
  have hc : (d.stacks 260).length ≤ n + 1 := by
    rw [hb.total]
    exact binaryNat_rawCount_length F
  have hzero := hb.low_empty 0 (by decide)
  obtain ⟨e, he, hout, _, _⟩ := exportCount_eval d
  refine ⟨_, e, ?_, ⟨he, ?_⟩, hout.trans hb.total⟩
  · have hi := hbound 256
    rw [hzero]
    simp only [List.length_nil]
    omega
  · intro p c hp ht i
    have hbits := exportCount_prefix_space d n bound hc hbound p c (by omega) ht
    have hi : (c.stacks i).length ≤ stackBits c.stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((c.stacks j).length))
        (Finset.mem_univ i)
    exact hi.trans hbits

private theorem widen {c : Code} {t B B' : Nat} {d e : Data}
    (h : BoundedEval c t d e B) (hle : B ≤ B') :
    BoundedEval c t d e B' :=
  ⟨h.eval, fun p q hp hq i => (h.space p q hp hq i).trans hle⟩

/-- Same existing startup, traversal, and export instructions, grouped
for sequential composition of their measured contracts. -/
def preparedCommand (leaf : Code) : Code :=
  .seq startup (.seq (loop 3 leaf) exportCount)

/-- End-to-end execution from a prepared, normalized machine frame, with
one actual leaf command and its explicit intermediate contract. Counts
all startup, visit and export instructions; no extra traversal is run. -/
theorem prepared_execution {n : Nat} (F : RawCNF n)
    (threshold : List Bool) (leaf : Code) (d : Data)
    (leafTime parameterBound bound : Nat)
    (hwidth : ∀ C ∈ F, C.length ≤ 3)
    (hthreshold : BinaryArithmetic.toNat threshold = scheduleThreshold n)
    (hbody : d.stacks 265 =
      SparseCountProgram.encodeBody (ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F))
    (hheader : d.stacks 258 = Encoding.encodeNat n)
    (hthresholdPort : d.stacks 259 = threshold)
    (hpending : d.stacks 257 = [])
    (htotal : d.stacks 260 = [])
    (hleft : d.stacks 261 = [])
    (hright : d.stacks 262 = [])
    (hleafEmpty : d.stacks 263 = [])
    (hlow : ∀ i, i.val < 256 → d.stacks i = [])
    (hdimension : BinaryArithmetic.toNat (d.stacks 264) =
      4 * BinaryArithmetic.toNat threshold ^ (3 - 1))
    (hambient : BinaryArithmetic.toNat (d.stacks 267) = n)
    (hparameterLength : (d.stacks 264).length ≤ parameterBound)
    (hambientLength : (d.stacks 267).length ≤ n + 1)
    (hstartup : stackBits d.stacks +
      8 * (SparseCountProgram.encodeBody (ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F)).length + 16 ≤ bound)
    (houter : outerSpace n F.length threshold.length ≤ bound)
    (hleaf : LeafContract (n := n) 3 threshold parameterBound leaf leafTime bound) :
    ∃ visits t e, t ≤
      8 * (SparseCountProgram.encodeBody (ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F)).length + 16 +
      (visits * (visitTime 3 n (SparseCountProgram.formulaBound n 3)
        threshold.length leafTime bound + 1) + 1) +
      (2 * bound + 7 * (n + 1) + 11) ∧
      BoundedEval (preparedCommand leaf) t d e (1224 * bound + 7 * n + 19) ∧
      e.stacks 256 = binaryNat (rawCount F) ∧
      Transitions 3 (scheduleThreshold n) visits
        ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩ ⟨[], rawCount F⟩ ∧
      (visits : ℝ) ≤
        ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
        (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  obtain ⟨a, ha, hb, hframe⟩ :=
    startup_execution (ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F) threshold d
      hbody hheader hthresholdPort hpending htotal hleft hright hleafEmpty hlow
  have ha' := widen ha hstartup
  have hdim := hframe 264 (by simp)
  have hamb := hframe 267 (by simp)
  obtain ⟨visits, tl, b, htl, hl, hfinal, htrace, hsharp⟩ :=
    execution F threshold leaf a leafTime parameterBound bound hwidth hthreshold hb
      (by rw [hdim]; exact hdimension) (by rw [hamb]; exact hambient)
      (by rw [hdim]; exact hparameterLength) (by rw [hamb]; exact hambientLength)
      ha'.final_bound houter hleaf
  obtain ⟨te, e, hte, he, hout⟩ := export_execution F threshold b bound hfinal hl.final_bound
  have hwide : bound ≤ 1224 * bound + 7 * n + 19 := by omega
  have hwhole := (widen ha' hwide).seq ((widen hl hwide).seq he)
  refine ⟨visits, _, e, ?_, hwhole, hout, htrace, hsharp⟩
  omega


/-- A common polynomial input volume at the prepared DFS boundary.
The threshold length is deliberately charged as a physical word length. -/
def outerVolume (n clauses thresholdLength : Nat) : Nat :=
  SparseCountProgram.formulaBound n 3 + n + 3 * clauses + thresholdLength + 3

/-- Fixed degree four in outerVolume (itself a fixed polynomial in
ambient size, input clause count and threshold word length). -/
theorem outerSpace_polynomial (n clauses thresholdLength : Nat) :
    outerSpace n clauses thresholdLength ≤
      (100000000 + SparsePriorityProgram.Selector.selectorCoefficient 3) *
        outerVolume n clauses thresholdLength ^ 4 := by
  exact DFSResourceArithmetic.outerSpace_le (SparseCountProgram.formulaBound n 3)
    n clauses thresholdLength (SparsePriorityProgram.Selector.selectorCoefficient 3)

/-- Per-visit controller work is polynomial plus the actual leaf time
and the explicit linear cleanup cost in the common space allowance.
Do not silently treat cleanup as independent of the leaf workspace. -/
theorem visitTime_polynomial (n clauses thresholdLength leafTime bound : Nat) :
    visitTime 3 n (SparseCountProgram.formulaBound n 3) thresholdLength leafTime bound + 1 ≤
      (100000000 + SparsePriorityProgram.Selector.selectorCoefficient 3) *
        outerVolume n clauses thresholdLength ^ 4 + leafTime + 514 * bound := by
  exact DFSResourceArithmetic.visitTime_le (SparseCountProgram.formulaBound n 3)
    n clauses thresholdLength (SparsePriorityProgram.Selector.selectorCoefficient 3)
    leafTime bound

/-- The sharp visit exponent rounded upward once is sublinear in the
original declared dimension, not the size of a reduced terminal. -/
theorem visitExponent_sublinear :
    SublinearExponent (fun n => n / scheduleScale n + 1) :=
  scheduled_sparse_rate_sublinear

/-- Integer upper bound for the actual reciprocal visit exponent. -/
theorem rounded_visit_bound (n visits : Nat)
    (h : (visits : ℝ) ≤
      ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
      (2 : ℝ)^((n : ℝ) / scheduleScale n)) :
    visits ≤ (SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1)^2 *
      2^(n / scheduleScale n + 1) := by
  let s := scheduleScale n
  have hs : 0 < s := by have := scheduleScale_ge n; omega
  have hr : n ≤ (n / s + 1) * s := by
    have hm := Nat.mod_lt n hs
    have he := Nat.mod_add_div n s
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / s) s]
    omega
  have hsr : 0 < (s : ℝ) := by exact_mod_cast hs
  have hcast : (n : ℝ) ≤ ((n / s + 1 : Nat) : ℝ) * (s : ℝ) := by
    exact_mod_cast hr
  have hdiv := (div_le_iff₀ hsr).2 hcast
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hdiv
  rw [Real.rpow_natCast] at hp
  have hh := h.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  exact_mod_cast hh


/-- The prefactor in the sharp traversal estimate is a single fixed
polynomial in the original variable count. The constant comes from
the actual threshold selector, not a separately chosen threshold. -/
theorem visitPrefactor_polynomial :
    ∃ K : Nat, ∀ n,
      (SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1)^2 ≤
        K * (n+3)^6 := by
  obtain ⟨C,hC⟩ := scheduleThreshold_quadratic
  refine ⟨(5+12*C)^2, ?_⟩
  intro n
  let X := n+3
  have hx : 0 < X := by dsimp [X]; omega
  have hs : scheduleScale n ≤ X := by
    unfold scheduleScale
    have h := (Nat.log2_le_self ((n+2).log2)).trans (Nat.log2_le_self (n+2))
    exact max_le (by dsimp [X]; omega) (by dsimp [X]; omega)
  have hM := (hC n).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hs 2))
  have hX2 : 1 ≤ X^2 := Nat.one_le_pow _ _ hx
  have hX3 : 1 ≤ X^3 := Nat.one_le_pow _ _ hx
  have hdepth : SparseCharging.depthConstant 3 (scheduleThreshold n) ≤
      (4+12*C)*X^2 := by
    rw [depthConstant_three, Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 4 hX2)
      (Nat.mul_le_mul_left 12 hM)
  have hn : n ≤ X := by dsimp [X]; omega
  have hprod := Nat.mul_le_mul hdepth hn
  have hbase : SparseCharging.depthConstant 3 (scheduleThreshold n)*n+1 ≤
      (5+12*C)*X^3 := by
    calc
      _ ≤ ((4+12*C)*X^2)*X+1 := Nat.add_le_add_right hprod 1
      _ = (4+12*C)*X^3+1 := by ring
      _ ≤ _ := by
        rw [show (5+12*C)*X^3 = (4+12*C)*X^3+X^3 by ring]
        omega
  calc
    _ ≤ ((5+12*C)*X^3)^2 := Nat.pow_le_pow_left hbase 2
    _ = (5+12*C)^2*X^6 := by ring

/-- The measured transition history has an input-independent polynomial
prefactor and one common sublinear integer exponent. -/
theorem uniform_visit_envelope :
    ∃ K : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n visits : Nat,
      (visits : ℝ) ≤
        ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
        (2 : ℝ)^((n : ℝ) / scheduleScale n) →
      visits ≤ K*(n+3)^6*2^(H n) := by
  obtain ⟨K,hK⟩ := visitPrefactor_polynomial
  refine ⟨K,fun n => n/scheduleScale n+1,visitExponent_sublinear,?_⟩
  intro n visits h
  exact (rounded_visit_bound n visits h).trans
    (Nat.mul_le_mul_right _ (hK n))

#print axioms visitPrefactor_polynomial
#print axioms uniform_visit_envelope

#print axioms outerSpace_polynomial
#print axioms visitTime_polynomial
#print axioms visitExponent_sublinear
#print axioms rounded_visit_bound


/-- Map the recovered normalizer's body port to the actual DFS current
body port. All other normalizer stacks are low scratch. -/
def normalizationStack : Fin 16 ↪ Fin 1220 where
  toFun := ![0,1,2,3,4,5,6,7,8,9,10,11,12,265,14,15]
  inj' := by decide

def normalizeBody : Code :=
  .call (ProgramLinking.liftProgram SubexpNormalizationProgram.program
    (registers 15 (by decide)) normalizationStack)

/-- A raw encoded clause list already loaded into the DFS body port is
normalized by the real finite program. All its scratch is cleared and
every persistent input/header/parameter port is preserved. This does not
yet parse the external input header or load the raw body. -/
theorem normalizeBody_execution {n : Nat} (F : RawCNF n) (d : Data)
    (hbody : d.stacks 265 = SparseCountProgram.encodeBody F)
    (hlow : ∀ i, i.val < 256 → d.stacks i = []) :
    ∃ t e, t ≤ 3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 ∧
      BoundedEval normalizeBody t d e
        (stackBits d.stacks + 3300 * ((SparseCountProgram.encodeBody F).length + 1)^2) ∧
      e.stacks 265 = SparseCountProgram.encodeBody (ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F) ∧
      (∀ i, i.val < 256 → e.stacks i = []) ∧
      (∀ i, 256 ≤ i.val → i ≠ 265 → e.stacks i = d.stacks i) := by
  let reg := registers 15 (by decide)
  let a := projectState reg normalizationStack d
  have hsource : a.stacks 13 =
      SubexpNormalizationProgram.formulaCode (F.map (List.map Encoding.literalCode)) := by
    exact hbody
  have hready : SubexpNormalizationProgram.Ready a := by
    intro i hi
    apply hlow
    exact (by decide : ∀ j : Fin 16, j ≠ 13 → (normalizationStack j).val < 256) i hi
  obtain ⟨b, hb, hout, t, ht, htrace⟩ :=
    SubexpNormalizationProgram.program_runsIn (F.map (List.map Encoding.literalCode))
      a hsource hready
  let e := embedState reg normalizationStack d b
  have he : Eval normalizeBody t d e :=
    eval_call_from_state SubexpNormalizationProgram.program reg normalizationStack d
      reg.injective normalizationStack.injective htrace
  have ht' : t ≤ 3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 := ht
  rw [ExecCNFCodeTransport.normalize_literalCode F] at hout
  refine ⟨t, e, ht', ⟨he, ?_⟩, ?_, ?_, ?_⟩
  · intro p c hp hc i
    have hbits := trace_dataBits (compiled normalizeBody 256 256) hc
    have hi : (c.stacks i).length ≤ stackBits c.stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((c.stacks j).length))
        (Finset.mem_univ i)
    change stackBits c.stacks ≤ stackBits d.stacks + p at hbits
    exact hi.trans (hbits.trans (Nat.add_le_add_left (hp.trans ht') _))
  · exact (embedState_stack reg normalizationStack d b normalizationStack.injective 13).trans hout
  · intro i hi
    by_cases hm : ∃ j, normalizationStack j = i
    · obtain ⟨j, rfl⟩ := hm
      have hj : j ≠ 13 := by
        intro h
        subst j
        change 265 < 256 at hi
        omega
      exact (embedState_stack reg normalizationStack d b normalizationStack.injective j).trans
        (hb j hj)
    · exact (embedState_stack_frame reg normalizationStack d b i hm).trans (hlow i hi)
  · intro i hi hne
    apply embedState_stack_frame reg normalizationStack d b
    rintro ⟨j, rfl⟩
    by_cases hj : j = 13
    · subst j
      exact hne rfl
    · have h := (by decide : ∀ q : Fin 16, q ≠ 13 → (normalizationStack q).val < 256) j hj
      omega

#print axioms normalizeBody_execution

#print axioms export_execution
#print axioms prepared_execution

#print axioms startup_execution

#print axioms terminal_density
#print axioms execution

/-- The loaded raw body is normalized before the verified prepared DFS
command. Parameter selection and external input decoding are still
separate executable phases. -/
def rawBodyCommand (leaf : Code) : Code :=
  .seq normalizeBody (preparedCommand leaf)

/-- Normalization followed by the same measured DFS and canonical export.
The intermediate frame is produced by an actual execution. Its total
stack size is charged once, via the trace growth bound, rather than
assuming a prepared normalized frame for free. -/
theorem rawBody_execution {n : Nat} (F : RawCNF n)
    (threshold : List Bool) (leaf : Code) (d : Data)
    (leafTime parameterBound bound : Nat)
    (hwidth : ∀ C ∈ F, C.length ≤ 3)
    (hthreshold : BinaryArithmetic.toNat threshold = scheduleThreshold n)
    (hbody : d.stacks 265 = SparseCountProgram.encodeBody F)
    (hheader : d.stacks 258 = Encoding.encodeNat n)
    (hthresholdPort : d.stacks 259 = threshold)
    (hpending : d.stacks 257 = [])
    (htotal : d.stacks 260 = [])
    (hleft : d.stacks 261 = [])
    (hright : d.stacks 262 = [])
    (hleafEmpty : d.stacks 263 = [])
    (hlow : ∀ i, i.val < 256 → d.stacks i = [])
    (hdimension : BinaryArithmetic.toNat (d.stacks 264) =
      4 * BinaryArithmetic.toNat threshold ^ (3 - 1))
    (hambient : BinaryArithmetic.toNat (d.stacks 267) = n)
    (hparameterLength : (d.stacks 264).length ≤ parameterBound)
    (hambientLength : (d.stacks 267).length ≤ n + 1)
    (hsetup : stackBits d.stacks +
      3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      8 * SparseCountProgram.formulaBound n 3 + 16 ≤ bound)
    (houter : outerSpace n F.length threshold.length ≤ bound)
    (hleaf : LeafContract (n := n) 3 threshold parameterBound leaf leafTime bound) :
    ∃ visits t e, t ≤
      3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      (8 * SparseCountProgram.formulaBound n 3 + 16 +
        (visits * (visitTime 3 n (SparseCountProgram.formulaBound n 3)
          threshold.length leafTime bound + 1) + 1) +
        (2 * bound + 7 * (n + 1) + 11)) ∧
      BoundedEval (rawBodyCommand leaf) t d e (1224 * bound + 7 * n + 19) ∧
      e.stacks 256 = binaryNat (rawCount F) ∧
      Transitions 3 (scheduleThreshold n) visits
        ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩ ⟨[], rawCount F⟩ ∧
      (visits : ℝ) ≤
        ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
        (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  obtain ⟨tn, a, htn, hn, hanorm, halow, haframe⟩ :=
    normalizeBody_execution F d hbody hlow
  have hlen := SparseCountProgram.encodeBody_normalize_length_le F 3 hwidth
  have hbits := trace_dataBits (compiled normalizeBody 256 256)
    (compiled_trace hn.eval 256 256)
  change stackBits a.stacks ≤ stackBits d.stacks + tn at hbits
  have hastart : stackBits a.stacks +
      8 * (SparseCountProgram.encodeBody (ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F)).length + 16 ≤
      bound := by omega
  have hd := haframe 264 (by decide) (by decide)
  have ha := haframe 267 (by decide) (by decide)
  obtain ⟨visits, tp, e, htp, hp, hout, htrace, hsharp⟩ :=
    prepared_execution F threshold leaf a leafTime parameterBound bound hwidth hthreshold hanorm
      ((haframe 258 (by decide) (by decide)).trans hheader)
      ((haframe 259 (by decide) (by decide)).trans hthresholdPort)
      ((haframe 257 (by decide) (by decide)).trans hpending)
      ((haframe 260 (by decide) (by decide)).trans htotal)
      ((haframe 261 (by decide) (by decide)).trans hleft)
      ((haframe 262 (by decide) (by decide)).trans hright)
      ((haframe 263 (by decide) (by decide)).trans hleafEmpty) halow
      (by rw [hd]; exact hdimension) (by rw [ha]; exact hambient)
      (by rw [hd]; exact hparameterLength) (by rw [ha]; exact hambientLength)
      hastart houter hleaf
  have hnwide := widen hn (show stackBits d.stacks +
      3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 ≤
      1224 * bound + 7 * n + 19 by omega)
  refine ⟨visits, tn + tp, e, ?_, hnwide.seq hp, hout, htrace, hsharp⟩
  omega

#print axioms rawBody_execution


/-- The uniform visit envelope is applied to the same witness as the actual
raw-body execution. Setup, export, and workspace-dependent cleanup are
retained in the bound; no unmeasured traversal is substituted. -/
theorem rawBody_runtime_envelope {n : Nat} (F : RawCNF n)
    (threshold : List Bool) (leaf : Code) (d : Data)
    (leafTime parameterBound bound : Nat)
    (hwidth : ∀ C ∈ F, C.length ≤ 3)
    (hthreshold : BinaryArithmetic.toNat threshold = scheduleThreshold n)
    (hbody : d.stacks 265 = SparseCountProgram.encodeBody F)
    (hheader : d.stacks 258 = Encoding.encodeNat n)
    (hthresholdPort : d.stacks 259 = threshold)
    (hpending : d.stacks 257 = [])
    (htotal : d.stacks 260 = [])
    (hleft : d.stacks 261 = [])
    (hright : d.stacks 262 = [])
    (hleafEmpty : d.stacks 263 = [])
    (hlow : ∀ i, i.val < 256 → d.stacks i = [])
    (hdimension : BinaryArithmetic.toNat (d.stacks 264) =
      4 * BinaryArithmetic.toNat threshold ^ (3 - 1))
    (hambient : BinaryArithmetic.toNat (d.stacks 267) = n)
    (hparameterLength : (d.stacks 264).length ≤ parameterBound)
    (hambientLength : (d.stacks 267).length ≤ n + 1)
    (hsetup : stackBits d.stacks +
      3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      8 * SparseCountProgram.formulaBound n 3 + 16 ≤ bound)
    (houter : outerSpace n F.length threshold.length ≤ bound)
    (hleaf : LeafContract (n := n) 3 threshold parameterBound leaf leafTime bound) :
    ∃ visits t e,
      t ≤ 3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
        8 * SparseCountProgram.formulaBound n 3 + 16 +
        ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1)^2 *
          2^(n/scheduleScale n+1)) *
          ((100000000 + SparsePriorityProgram.Selector.selectorCoefficient 3) *
            outerVolume n F.length threshold.length ^ 4 + leafTime + 514 * bound) +
        (2 * bound + 7 * (n + 1) + 12) ∧
      BoundedEval (rawBodyCommand leaf) t d e (1224 * bound + 7 * n + 19) ∧
      e.stacks 256 = binaryNat (rawCount F) ∧
      Transitions 3 (scheduleThreshold n) visits
        ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩ ⟨[], rawCount F⟩ := by
  obtain ⟨visits,t,e,ht,he,hout,htrace,hsharp⟩ :=
    rawBody_execution F threshold leaf d leafTime parameterBound bound
      hwidth hthreshold hbody hheader hthresholdPort hpending htotal hleft hright
      hleafEmpty hlow hdimension hambient hparameterLength hambientLength hsetup houter hleaf
  have hvisit := rounded_visit_bound n visits hsharp
  have hcost := visitTime_polynomial n F.length threshold.length leafTime bound
  have hmul := Nat.mul_le_mul hvisit hcost
  exact ⟨visits,t,e,by omega,he,hout,htrace⟩

#print axioms rawBody_runtime_envelope


/-- External raw input uses the existing unary dimension header followed
by the ordered clause-list body. No separate normalized encoding is
needed at the external boundary. -/
def rawInputWord {n : Nat} (F : RawCNF n) : List Bool :=
  Encoding.encodeNat n ++ SparseCountProgram.encodeBody F

def copyInput : Code :=
  .call (StackRoutines.copyProgram 256 265 0 0 1)

def seedHeader : Code :=
  .base (.seq (.atom (.set 0 false)) (.atom (.push 258 0)))

def headerStack : Fin 2 ↪ Fin 1220 where
  toFun := ![265,258]
  inj' := by decide

def parseHeader : Code :=
  .call (ProgramLinking.liftProgram ParserProgram.natProgram
    (registers 2 (by decide)) headerStack)

def loadInput : Code := .seq copyInput (.seq seedHeader parseHeader)

/-- The original word stays on stack 256. A charged copy followed by
the existing unary parser produces the exact raw body and the existing
DFS unary header, including its terminating false bit. All other
stacks, including any previously empty workspace, are preserved. -/
theorem loadInput_execution {n : Nat} (F : RawCNF n) (d : Data)
    (hsource : d.stacks 256 = rawInputWord F)
    (htmp : d.stacks 0 = [])
    (hbody : d.stacks 265 = [])
    (hheader : d.stacks 258 = []) :
    ∃ e, BoundedEval loadInput
      (7 * (rawInputWord F).length + 4 * n + 11) d e
      (stackBits d.stacks + 7 * (rawInputWord F).length + 4 * n + 11) ∧
      e.stacks 265 = SparseCountProgram.encodeBody F ∧
      e.stacks 258 = Encoding.encodeNat n ∧
      (∀ i, i ≠ 265 → i ≠ 258 → e.stacks i = d.stacks i) := by
  let a : Data :=
    ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 256 265 d.stacks⟩
  have hcopy : Eval copyInput (7 * (d.stacks 256).length + 5) d a :=
    Eval.call _ (ListRegisterProgram.copy_run 256 265 0 0 1
      (by decide) (by decide) (by decide) (by decide) d.regs d.stacks htmp)
  have habody : a.stacks 265 = rawInputWord F := by
    change StackRoutines.copyStacks 256 265 d.stacks 265 = _
    rw [StackRoutines.copyStacks_dst, hsource, hbody, List.append_nil]
  have haframe (i : Fin 1220) (hi : i ≠ 265) : a.stacks i = d.stacks i :=
    StackRoutines.copyStacks_frame 256 265 i d.stacks hi
  let q : Data :=
    ⟨Function.update a.regs 0 false, Function.update a.stacks 258 [false]⟩
  have hseed : Eval seedHeader 2 a q := by
    have hempty : a.stacks 258 = [] := (haframe 258 (by decide)).trans hheader
    have h := (StructuredProgram.Eval.atom (.set (0 : Fin 80) false) a).seq
      (StructuredProgram.Eval.atom (.push (258 : Fin 1220) (0 : Fin 80)) _)
    simpa [seedHeader, q, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr, hempty]
      using Eval.base h
  have hqbody : q.stacks 265 = rawInputWord F := by
    change Function.update a.stacks 258 [false] 265 = _
    rw [Function.update_of_ne (by decide : (265 : Fin 1220) ≠ 258)]
    exact habody
  have hqheader : q.stacks 258 = [false] := by
    change Function.update a.stacks 258 [false] 258 = _
    exact Function.update_self _ _ _
  let reg := registers 2 (by decide)
  let p : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair (q.regs 0) (q.regs 1),
      ParserProgram.pair (rawInputWord F) [false]⟩
  let b : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair false true,
      ParserProgram.pair (SparseCountProgram.encodeBody F) (Encoding.encodeNat n)⟩
  have hproj : projectState reg headerStack q = p := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i
      · exact hqbody
      · exact hqheader
  have htrace := ParserProgram.nat_trace n (SparseCountProgram.encodeBody F) [false]
    (q.regs 0) (q.regs 1)
  change Trace ParserProgram.natProgram (4*n+4)
    (p.withPC (some ParserProgram.natProgram.entry)) (b.withPC none) at htrace
  rw [← hproj] at htrace
  let e := embedState reg headerStack q b
  have hparse : Eval parseHeader (4*n+4) q e :=
    eval_call_from_state ParserProgram.natProgram reg headerStack q
      reg.injective headerStack.injective htrace
  have hwhole : Eval loadInput (7 * (rawInputWord F).length + 4*n + 11) d e := by
    have h := hcopy.seq (hseed.seq hparse)
    rw [hsource] at h
    have ht : 7 * (rawInputWord F).length + 4 * n + 11 =
        7 * (rawInputWord F).length + 5 + (2 + (4 * n + 4)) := by omega
    rw [ht]
    exact h
  refine ⟨e, ⟨hwhole, ?_⟩, ?_, ?_, ?_⟩
  · intro t c ht hc i
    have hbits := trace_dataBits (compiled loadInput 256 256) hc
    have hi : (c.stacks i).length ≤ stackBits c.stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((c.stacks j).length))
        (Finset.mem_univ i)
    change stackBits c.stacks ≤ stackBits d.stacks + t at hbits
    have hh := hi.trans hbits
    omega
  · exact embedState_stack reg headerStack q b headerStack.injective 0
  · exact embedState_stack reg headerStack q b headerStack.injective 1
  · intro i hc hh
    have hi : ¬ ∃ j, headerStack j = i := by
      rintro ⟨j, rfl⟩
      fin_cases j
      · exact hc rfl
      · exact hh rfl
    rw [embedState_stack_frame reg headerStack q b i hi]
    change Function.update a.stacks 258 [false] i = _
    rw [Function.update_of_ne hh]
    exact haframe i hc

#print axioms loadInput_execution

end GIR.Complexity.ScheduledDFS
