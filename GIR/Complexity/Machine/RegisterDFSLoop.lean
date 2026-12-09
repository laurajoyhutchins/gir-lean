import GIR.Complexity.Machine.RegisterDFSVisit

/-! The register-parametric controller terminates by exactly the original
semantic frontier potential, without constructing a reference small-machine
execution for the wide leaf. The same transition history determines the
final count and sharp visit bound. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSRefinement

variable {R n : Nat}

theorem execute (hR : 80 ≤ R) (k M : ℕ) (threshold : List Bool) (leaf : Code R) (budget bound : ℕ)
    (I : Frontier n → Data R → Prop) (hM : 2 ≤ M)
    (hboundary : ∀ s d, I s d → Boundary hR threshold s d)
    (hspace : ∀ s d, I s d → ∀ i, (d.stacks i).length ≤ bound)
    (hbody : ∀ (node : Node n) rest total d, I ⟨node :: rest, total⟩ d →
      ∃ next t, t ≤ budget ∧ ∃ e, BoundedEval (body hR k leaf) t d e bound ∧
        Transition k M ⟨node :: rest, total⟩ next ∧ I next e)
    (s : Frontier n) (d : Data R) (hI : I s d) :
    ∃ visits t total e, t ≤ visits * (budget + 1) + 1 ∧
      BoundedEval (loop hR k leaf) t d e bound ∧
      Transitions k M visits s ⟨[], total⟩ ∧ I ⟨[], total⟩ e := by
  generalize hm : DFSCompletedTree.potential s = measure
  induction measure using Nat.strong_induction_on generalizing s d with
  | h measure ih =>
    rcases s with ⟨pending, total⟩
    cases pending with
    | nil =>
      have hf : d.regs (regs hR 2) = false := by
        simpa using (hboundary ⟨[], total⟩ d hI).continue_flag
      refine ⟨0, 1, total, d, by simp, ⟨.while_false hf, ?_⟩, .refl _, hI⟩
      exact StructuredSpace.while_false_stack_bound (body hR k leaf) (regs hR 2) d hf
        (hspace ⟨[], total⟩ d hI) (compiled (loop hR k leaf) 256 256)
        (siteAddress (loop hR k leaf)) (exitAddress (loop hR k leaf))
        (compiled_site (loop hR k leaf) 256 256)
    | cons node rest =>
      obtain ⟨next, tb, htb, afterBody, hb, transition, hnext⟩ :=
        hbody node rest total d hI
      have hlt : DFSCompletedTree.potential next < measure :=
        hm ▸ DFSCompletedTree.transition_potential_lt transition hM
      obtain ⟨visits, t, result, final, ht, he, transitions, hfinal⟩ :=
        ih _ hlt next afterBody hnext rfl
      have hf : d.regs (regs hR 2) = true := by
        simpa using (hboundary ⟨node :: rest, total⟩ d hI).continue_flag
      refine ⟨visits + 1, tb + t + 1, result, final, ?_,
        ⟨.while_true hf hb.eval he.eval, ?_⟩, .cons transition transitions, hfinal⟩
      · simp only [Nat.add_mul, Nat.one_mul]
        omega
      · exact StructuredSpace.while_true_stack_bound hf hb.eval he.eval 256 256
          hb.space he.space (compiled (loop hR k leaf) 256 256)
          (siteAddress (loop hR k leaf)) (exitAddress (loop hR k leaf))
          (compiled_site (loop hR k leaf) 256 256)

/-- The exact completed count and sharp node budget refer to the same
measured while execution, whose uniform prefix bound is independent of visits. -/
theorem execute_sharp (hR : 80 ≤ R) (k : ℕ) (σ : ℚ) (hk : 2 ≤ k) (hσ : 0 < σ)
    (threshold : List Bool) (leaf : Code R) (budget bound : ℕ)
    (I : Frontier n → Data R → Prop)
    (hboundary : ∀ s d, I s d → Boundary hR threshold s d)
    (hspace : ∀ s d, I s d → ∀ i, (d.stacks i).length ≤ bound)
    (hbody : ∀ (node : Node n) rest total d, I ⟨node :: rest, total⟩ d →
      ∃ next t, t ≤ budget ∧ ∃ e, BoundedEval (body hR k leaf) t d e bound ∧
        Transition k (SparseBudget.chooseForSigma k σ hσ) ⟨node :: rest, total⟩ next ∧ I next e)
    (F : RawCNF n) (d : Data R) (hv : Valid k F) (hI : I ⟨[⟨F, 0⟩], 0⟩ d) :
    ∃ visits t e, t ≤ visits * (budget + 1) + 1 ∧
      BoundedEval (loop hR k leaf) t d e bound ∧
      Boundary (n := n) hR threshold ⟨[], rawCount F⟩ e ∧
      (visits : ℝ) ≤
        ((SparseCharging.depthConstant k (SparseBudget.chooseForSigma k σ hσ) * n + 1 : ℕ) : ℝ) ^ 2 *
          (2 : ℝ) ^ ((σ : ℝ) * n) := by
  have hM := (SparseBudget.chooseM_spec k σ.num.natAbs σ.den
    (SparseBudget.rational_data σ hσ).1).1
  obtain ⟨visits, t, total, e, ht, he, transitions, hfinal⟩ :=
    execute hR k (SparseBudget.chooseForSigma k σ hσ) threshold leaf budget bound I hM
      hboundary hspace hbody ⟨[⟨F, 0⟩], 0⟩ d hI
  have hcount := transitions.finished_count
  refine ⟨visits, t, e, ht, he, ?_, ?_⟩
  · simpa only [hcount] using hboundary ⟨[], total⟩ e hfinal
  · exact DFSCompletedTree.completed_visits_bound k σ hk hσ hv transitions


theorem normalized_loop (hR : 80 ≤ R) (k : ℕ) (threshold : List Bool) (leaf : Code R)
    (F : RawCNF n) (d : Data R) (leafTime parameterBound bound : ℕ)
    (hk : 2 ≤ k) (hM : 2 ≤ BinaryArithmetic.toNat threshold)
    (hwidth : ∀ C ∈ F, C.length ≤ k)
    (hb : Boundary hR threshold ⟨[⟨ExecCNF.normalize SAT.Literal.negate F, 0⟩], 0⟩ d)
    (hdimension : BinaryArithmetic.toNat (d.stacks 264) =
      4 * BinaryArithmetic.toNat threshold ^ (k - 1))
    (hambient : BinaryArithmetic.toNat (d.stacks 267) = n)
    (hparameterLength : (d.stacks 264).length ≤ parameterBound)
    (hambientLength : (d.stacks 267).length ≤ n + 1)
    (hbound : ∀ i, (d.stacks i).length ≤ bound)
    (hpop : n + 1 + SparseDFSBoundarySpace.frontierBound (SparseCountProgram.formulaBound n k)
      (F.length * k) + 11 * SparseCountProgram.formulaBound n k + 13 ≤ bound)
    (hselect : (SparsePriorityProgram.Selector.selectorCoefficient k + 24) *
      (SparseCountProgram.formulaBound n k + threshold.length + 1) ^ 4 ≤ bound)
    (hbranch : SparseDFSBoundarySpace.frontierBound (SparseCountProgram.formulaBound n k)
      (F.length * k) + (n + 1) +
      620001 * (4 * SparseCountProgram.formulaBound n k + 3) ^ 2 ≤ bound)
    (hadd : 100 * (n + 1) ≤ bound)
    (hleaf : LeafContract (n := n) hR k threshold parameterBound leaf leafTime bound) :
    ∃ visits t e, t ≤ visits *
        (visitTime k n (SparseCountProgram.formulaBound n k) threshold.length leafTime bound + 1) + 1 ∧
      BoundedEval (loop hR k leaf) t d e bound ∧
      Boundary (n := n) hR threshold ⟨[], rawCount F⟩ e ∧
      Transitions k (BinaryArithmetic.toNat threshold) visits
        ⟨[⟨ExecCNF.normalize SAT.Literal.negate F, 0⟩], 0⟩ ⟨[], rawCount F⟩ := by
  let initial : Frontier n := ⟨[⟨ExecCNF.normalize SAT.Literal.negate F, 0⟩], 0⟩
  let I : Frontier n → Data R → Prop := fun s e =>
    (∃ visits, Transitions k (BinaryArithmetic.toNat threshold) visits initial s) ∧
      Boundary hR threshold s e ∧ (∀ i, (e.stacks i).length ≤ bound) ∧
      BinaryArithmetic.toNat (e.stacks 264) = 4 * BinaryArithmetic.toNat threshold ^ (k - 1) ∧
      BinaryArithmetic.toNat (e.stacks 267) = n ∧
      (e.stacks 264).length ≤ parameterBound ∧ (e.stacks 267).length ≤ n + 1
  have start : I initial d :=
    ⟨⟨0, .refl _⟩, hb, hbound, hdimension, hambient, hparameterLength, hambientLength⟩
  have step : ∀ (node : Node n) rest total e, I ⟨node :: rest, total⟩ e →
      ∃ next t, t ≤ visitTime k n (SparseCountProgram.formulaBound n k)
          threshold.length leafTime bound ∧ ∃ f, BoundedEval (body hR k leaf) t e f bound ∧
        Transition k (BinaryArithmetic.toNat threshold) ⟨node :: rest, total⟩ next ∧ I next f := by
    intro node rest total e invariant
    obtain ⟨⟨visits, trace⟩, boundary, sourceBound, dimension, ambient,
      parameterLength, ambientLength⟩ := invariant
    have valid := (trace.normalized_pending_invariants F hM hwidth).1 node (List.mem_cons_self)
    have bodyLen := SparseCountProgram.encodeBody_length_le node.formula k valid.literal_nodup
      valid.clause_nodup (formulaSet_width_le node.formula valid.width)
    have pendingLen := DFSNative.remaining_bytes_le F node rest hM hwidth trace
    have inputVolume := SparseSelectorRefinement.inputVolume_le_formulaBound node.formula threshold k
      valid.width valid.literal_nodup valid.clause_nodup
    obtain ⟨next, t, ht, f, he, transition, nextBoundary, setupFrame⟩ :=
      body_refinement hR threshold leaf node rest total parameterBound leafTime bound e hk hM valid boundary
        dimension ambient parameterLength ambientLength trace.next_sum_le_pow sourceBound
        (by omega)
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left inputVolume 4)).trans hselect)
        (by
          have hp := Nat.mul_le_mul_left 620001
            (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 4 bodyLen) 3) 2)
          omega)
        hadd hleaf
    refine ⟨next, t, ht.trans (visitTime_mono k n _ _ threshold.length leafTime bound bodyLen),
      f, he, transition, ?_⟩
    refine ⟨⟨visits + 1, trace.trans (.cons transition (.refl _))⟩,
      nextBoundary, he.final_bound, ?_, ?_, ?_, ?_⟩
    · rw [setupFrame 264 (by simp)]
      exact dimension
    · rw [setupFrame 267 (by simp)]
      exact ambient
    · rw [setupFrame 264 (by simp)]
      exact parameterLength
    · rw [setupFrame 267 (by simp)]
      exact ambientLength
  obtain ⟨visits, t, total, e, ht, he, transitions, final⟩ := execute hR k
    (BinaryArithmetic.toNat threshold) threshold leaf
    (visitTime k n (SparseCountProgram.formulaBound n k) threshold.length leafTime bound)
    bound I hM (fun _ _ h => h.2.1) (fun _ _ h => h.2.2.1) step initial d start
  have total_eq : total = rawCount F := by
    simpa only [rawCount_normalize] using transitions.finished_count
  subst total
  exact ⟨visits, t, e, ht, he, final.2.1, transitions⟩


#print axioms execute
#print axioms execute_sharp
#print axioms normalized_loop
end GIR.Complexity.RegisterDFS
