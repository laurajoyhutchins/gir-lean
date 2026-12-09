import GIR.Complexity.Machine.RegisterDFS

/-! A native leaf can use all R registers. The selector, splitter, frontier
and count routines are actual lifted finite programs on the original 80
ports. No reference execution of the leaf on the smaller machine is needed. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSRefinement

variable {R n : Nat}

abbrev Boundary (hR : 80 ≤ R) (threshold : List Bool) (s : Frontier n) (d : Data R) :=
  SparseDFSRefinement.Boundary threshold s (project hR d)

abbrev LeafReady (hR : 80 ≤ R) (k : Nat) (threshold : List Bool) (parameterBound : Nat)
    (F : RawCNF n) (d : Data R) :=
  DFSVisit.LeafReady k threshold parameterBound F (project hR d)

abbrev LeafDone (hR : 80 ≤ R) (F : RawCNF n) (d e : Data R) :=
  DFSVisit.LeafDone F (project hR d) (project hR e)

structure LeafContract (hR : 80 ≤ R) (k : Nat) (threshold : List Bool)
    (parameterBound : Nat) (leaf : Code R) (time space : Nat) : Prop where
  execution : ∀ (F : RawCNF n) (d : Data R), Valid k F →
    LeafReady hR k threshold parameterBound F d →
    SparsePriority.select (ExecCNF.formulaSet F) (BinaryArithmetic.toNat threshold) = none →
    (∀ i, (d.stacks i).length ≤ space) →
    ∃ t ≤ time, ∃ e, BoundedEval leaf t d e space ∧ LeafDone hR F d e

def body (hR : 80 ≤ R) (k : Nat) (leaf : Code R) : Code R :=
  .seq (lift hR SparseDFSProgram.popCurrent)
    (.seq (lift hR (SparseDFSProgram.selectCurrent k))
      (.seq (.ite (regs hR 23) (lift hR SparseDFSProgram.branch)
        (.seq leaf (lift hR SparseDFSProgram.accumulate)))
        (lift hR SparseDFSProgram.finishVisit)))

def loop (hR : 80 ≤ R) (k : Nat) (leaf : Code R) : Code R :=
  .while (regs hR 2) (body hR k leaf)

/-- Exactly four relocated calls per visit, in either branch. The
original condition/while charges remain in the existing bound. -/
def visitTime (k n bodyLength thresholdLength leafTime bound : Nat) : Nat :=
  DFSVisit.visitTime k n bodyLength thresholdLength leafTime bound + 4

theorem visitTime_mono (k n a b thresholdLength leafTime bound : Nat) (hab : a ≤ b) :
    visitTime k n a thresholdLength leafTime bound ≤
      visitTime k n b thresholdLength leafTime bound :=
  Nat.add_le_add_right (DFSNative.visitTime_mono k n a b thresholdLength leafTime bound hab) 4

/-- Concrete native wide visit: reuse the small routines' same execution
witnesses and prefix bounds, run the wide leaf directly, and retain the
original semantic frontier transition. -/
theorem body_refinement (hR : 80 ≤ R) {k : Nat} (threshold : List Bool) (leaf : Code R)
    (node : Node n) (rest : List (Node n)) (total parameterBound leafTime bound : Nat) (d : Data R)
    (hk : 2 ≤ k) (hM : 2 ≤ BinaryArithmetic.toNat threshold)
    (hv : Valid k node.formula) (hb : Boundary hR threshold ⟨node :: rest, total⟩ d)
    (hdimension : BinaryArithmetic.toNat (d.stacks 264) = 4 * BinaryArithmetic.toNat threshold ^ (k - 1))
    (hambient : BinaryArithmetic.toNat (d.stacks 267) = n)
    (hparameterLength : (d.stacks 264).length ≤ parameterBound)
    (hambientLength : (d.stacks 267).length ≤ n + 1)
    (hcount : total + rawCount node.formula ≤ 2 ^ n)
    (hbound : ∀ i, (d.stacks i).length ≤ bound)
    (hpop : n + 1 + (pendingBytes rest).length +
      11 * (SparseCountProgram.encodeBody node.formula).length + 13 ≤ bound)
    (hselect : (SparsePriorityProgram.Selector.selectorCoefficient k + 24) *
      SparseSelectorRefinement.inputVolume node.formula threshold ^ 4 ≤ bound)
    (hbranch : (pendingBytes rest).length + (n + 1) +
      620001 * (4 * (SparseCountProgram.encodeBody node.formula).length + 3) ^ 2 ≤ bound)
    (hadd : 100 * (n + 1) ≤ bound)
    (hleaf : LeafContract (n := n) hR k threshold parameterBound leaf leafTime bound) :
    ∃ next t, t ≤ visitTime k n (SparseCountProgram.encodeBody node.formula).length
        threshold.length leafTime bound ∧
      ∃ e, BoundedEval (body hR k leaf) t d e bound ∧
        Transition k (BinaryArithmetic.toNat threshold) ⟨node :: rest, total⟩ next ∧
        Boundary hR threshold next e ∧
        (∀ i, i ∈ ([256, 264, 266, 267] : List (Fin 1220)) → e.stacks i = d.stacks i) := by
  obtain ⟨a0, hpa, hcurrent, hpending, hpf, hlow, _, _, _, hpspace⟩ :=
    popCurrent_boundary threshold node rest total (project hR d) bound hb hbound
  have pop0 : DFSVisit.BoundedEval SparseDFSProgram.popCurrent
      (9 * (SparseCountProgram.encodeBody node.formula).length + 11) (project hR d) a0 bound :=
    ⟨hpa, fun t c ht hc i => (hpspace t c ht hc i).trans (max_le hpop le_rfl)⟩
  let a := install hR d a0
  have popEval := lift_bounded hR d a0 pop0 hbound
  obtain ⟨ts, hts, b0, hsb, hsf, hmissing, hfound, hsspace⟩ :=
    SparseSelectorRefinement.selectCurrent_execution node.formula threshold a0 bound hk hM
      hv.width hv.literal_nodup hv.clause_nodup hcurrent
      ((hpf 259 (by decide) (by decide)).trans hb.threshold)
      (fun i hi => hlow i (by omega)) pop0.final_bound
  have select0 : DFSVisit.BoundedEval (SparseDFSProgram.selectCurrent k) ts a0 b0 bound :=
    ⟨hsb, fun t c ht hc i => (hsspace t c ht hc i).trans (max_le hselect le_rfl)⟩
  let b := install hR a b0
  have selectEval : BoundedEval (lift hR (SparseDFSProgram.selectCurrent k)) (ts+1) a b bound :=
    lift_bounded hR a b0 (by simpa only [a,project_install] using select0) popEval.final_bound
  have highFrame (i : Fin 1220) (hi : 256 ≤ i.val) (hic : i ≠ 265) (hip : i ≠ 257) :
      b0.stacks i = d.stacks i := by
    exact (hsf i (by intro h; subst i; omega) (by intro h; subst i; omega)).trans (hpf i hic hip)
  have bPending : b0.stacks 257 = pendingBytes rest :=
    (hsf 257 (by decide) (by decide)).trans hpending
  have bCurrent : b0.stacks 265 = SparseCountProgram.encodeBody node.formula :=
    (hsf 265 (by decide) (by decide)).trans hcurrent
  have bHeader := (highFrame 258 (by decide) (by decide) (by decide)).trans hb.header
  have bThreshold := (highFrame 259 (by decide) (by decide) (by decide)).trans hb.threshold
  have bTotal := (highFrame 260 (by decide) (by decide) (by decide)).trans hb.total
  have bLeft := (highFrame 261 (by decide) (by decide) (by decide)).trans hb.left_empty
  have bRight := (highFrame 262 (by decide) (by decide) (by decide)).trans hb.right_empty
  have bLeaf := (highFrame 263 (by decide) (by decide) (by decide)).trans hb.leaf_empty
  cases hflag : b0.regs 23 with
  | false =>
    obtain ⟨hstacks, _, _, hnone, _, _⟩ := hmissing hflag
    have ready0 : DFSVisit.LeafReady k threshold parameterBound node.formula b0 :=
      ⟨bCurrent, by rw [highFrame 264 (by decide) (by decide) (by decide)]; exact hdimension,
        by rw [highFrame 267 (by decide) (by decide) (by decide)]; exact hambient,
        by rw [highFrame 264 (by decide) (by decide) (by decide)]; exact hparameterLength,
        by rw [highFrame 267 (by decide) (by decide) (by decide)]; exact hambientLength,
        bHeader, bThreshold, bLeft, bRight, bLeaf,
        fun i hi => (congrFun hstacks i).trans (hlow i hi)⟩
    have ready : LeafReady hR k threshold parameterBound node.formula b := by
      change DFSVisit.LeafReady k threshold parameterBound node.formula (project hR b)
      simpa only [b,project_install] using ready0
    obtain ⟨tl, htl, c, leafEval, done⟩ := hleaf.execution node.formula b hv ready hnone selectEval.final_bound
    have hdoneFrame (i : Fin 1220)
        (hi : i ∈ ([256,257,258,259,260,261,262,264,266,267] : List (Fin 1220))) :
        (project hR c).stacks i = b0.stacks i := by
      simpa only [b,project_install] using done.persistent i hi
    obtain ⟨ta, hta, f0, hacc, hvisit, hacframe, haspace⟩ :=
      accumulate_after_leaf threshold node rest total bound (project hR c)
        ((hdoneFrame 257 (by simp)).trans bPending)
        ((hdoneFrame 258 (by simp)).trans bHeader)
        ((hdoneFrame 259 (by simp)).trans bThreshold)
        ((hdoneFrame 260 (by simp)).trans bTotal)
        ((hdoneFrame 261 (by simp)).trans bLeft)
        ((hdoneFrame 262 (by simp)).trans bRight)
        done.count done.scratch hcount leafEval.final_bound
    have acc0 : DFSVisit.BoundedEval SparseDFSProgram.accumulate ta (project hR c) f0 bound :=
      ⟨hacc, fun t q ht hq i => (haspace t q ht hq i).trans (max_le hadd le_rfl)⟩
    let f := install hR c f0
    have accEval := lift_bounded hR c f0 acc0 leafEval.final_bound
    obtain ⟨tf, htf, e0, hfe, hboundary, hfframe, hfspace⟩ :=
      finishVisit_boundary threshold ⟨rest,total + rawCount node.formula⟩ f0 bound hvisit acc0.final_bound
    let e := install hR f e0
    have finishEval : BoundedEval (lift hR SparseDFSProgram.finishVisit) (tf+1) f e bound :=
      lift_bounded hR f e0 (by simpa only [f,project_install] using
        (show DFSVisit.BoundedEval SparseDFSProgram.finishVisit tf f0 e0 bound from ⟨hfe,hfspace⟩))
        accEval.final_bound
    have hf : b.regs (regs hR 23) = false := (install_reg hR a b0 23).trans hflag
    have whole := popEval.seq (selectEval.seq
      (((leafEval.seq accEval).ite_false (yes := lift hR SparseDFSProgram.branch) hf).seq finishEval))
    have hm := Nat.le_max_right (621000 * (4 * (SparseCountProgram.encodeBody node.formula).length + 3) ^ 2)
      (leafTime + 100 * (n + 1))
    refine ⟨⟨rest, total + rawCount node.formula⟩, _, ?_, e, whole,
      .leaf node rest total hnone, ?_, ?_⟩
    · unfold visitTime DFSVisit.visitTime SparseSelectorRefinement.inputVolume at *
      omega
    · change SparseDFSRefinement.Boundary threshold _ (project hR e)
      simpa only [e,project_install] using hboundary
    · intro i hi
      simp only [e,install_stack]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      all_goals rw [hfframe _ (by decide) (by decide),
        hacframe _ (by decide) (by decide) (by decide), hdoneFrame _ (by simp),
        highFrame _ (by decide) (by decide) (by decide)]
  | true =>
    obtain ⟨c, H, priority, _, hH, hS⟩ := hfound hflag
    have hclean : ∀ i : Fin 1220, i.val < 24 → i ≠ 9 → i ≠ 12 → b0.stacks i = [] := by
      intro i hi hi9 hi12
      rw [hsf i hi9 hi12]
      exact hlow i (by omega)
    obtain ⟨tb, htb, f0, hbf, transition, hvisit, hbspace⟩ :=
      branch_after_selection threshold node rest total bound H b0 hv priority bPending bHeader
        bThreshold bTotal bLeft bRight bLeaf bCurrent hH hS hclean select0.final_bound
    have hV := SparseDFSInvariantSpace.selected_inputVolume_le node.formula H priority.candidate
    have hVpow := Nat.pow_le_pow_left hV 2
    have branch0 : DFSVisit.BoundedEval SparseDFSProgram.branch tb b0 f0 bound := by
      refine ⟨hbf, ?_⟩
      intro t q ht hq i
      apply (hbspace t q ht hq i).trans
      apply max_le le_rfl
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left 620001 hVpow) _).trans hbranch
    let f := install hR b f0
    have branchEval : BoundedEval (lift hR SparseDFSProgram.branch) (tb+1) b f bound :=
      lift_bounded hR b f0 (by simpa only [b,project_install] using branch0) selectEval.final_bound
    obtain ⟨tf, htf, e0, hfe, hboundary, hfframe, hfspace⟩ :=
      finishVisit_boundary threshold _ f0 bound hvisit branch0.final_bound
    let e := install hR f e0
    have finishEval : BoundedEval (lift hR SparseDFSProgram.finishVisit) (tf+1) f e bound :=
      lift_bounded hR f e0 (by simpa only [f,project_install] using
        (show DFSVisit.BoundedEval SparseDFSProgram.finishVisit tf f0 e0 bound from ⟨hfe,hfspace⟩))
        branchEval.final_bound
    have hf : b.regs (regs hR 23) = true := (install_reg hR a b0 23).trans hflag
    have whole := popEval.seq (selectEval.seq
      ((branchEval.ite_true (no := .seq leaf (lift hR SparseDFSProgram.accumulate)) hf).seq finishEval))
    have htime := htb.trans (Nat.mul_le_mul_left 621000 hVpow)
    have hm := Nat.le_max_left (621000 * (4 * (SparseCountProgram.encodeBody node.formula).length + 3) ^ 2)
      (leafTime + 100 * (n + 1))
    refine ⟨_, _, ?_, e, whole, transition, ?_, ?_⟩
    · unfold visitTime DFSVisit.visitTime SparseSelectorRefinement.inputVolume at *
      omega
    · change SparseDFSRefinement.Boundary threshold _ (project hR e)
      simpa only [e,project_install] using hboundary
    · intro i hi
      simp only [e,install_stack]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      all_goals rw [hfframe _ (by decide) (by decide),
        SparseDFSResource.branch_preserves_other_high hbf _ (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        highFrame _ (by decide) (by decide) (by decide)]

#print axioms body_refinement
end GIR.Complexity.RegisterDFS
