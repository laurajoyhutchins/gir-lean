import GIR.Complexity.Machine.RegisterDFSLoop
import GIR.Complexity.Machine.ScheduledDFS

/-! Preserve the prepared and raw-body entry points at arbitrary register
capacity. The existing normalization, startup, and export execute on the
original register subbank. The loop and its leaf are native to R. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSRefinement
open ScheduledDFS (outerSpace)

variable {R : Nat}

theorem scheduled_execution (hR : 80 ≤ R) {n : Nat} (F : RawCNF n)
    (threshold : List Bool) (leaf : Code R) (d : Data R)
    (leafTime parameterBound bound : Nat)
    (hwidth : ∀ C ∈ F, C.length ≤ 3)
    (hthreshold : BinaryArithmetic.toNat threshold = scheduleThreshold n)
    (hb : Boundary hR threshold
      ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩ d)
    (hdimension : BinaryArithmetic.toNat (d.stacks 264) =
      4 * BinaryArithmetic.toNat threshold ^ (3 - 1))
    (hambient : BinaryArithmetic.toNat (d.stacks 267) = n)
    (hparameterLength : (d.stacks 264).length ≤ parameterBound)
    (hambientLength : (d.stacks 267).length ≤ n + 1)
    (hbound : ∀ i, (d.stacks i).length ≤ bound)
    (houter : outerSpace n F.length threshold.length ≤ bound)
    (hleaf : LeafContract (n := n) hR 3 threshold parameterBound leaf leafTime bound) :
    ∃ visits t e, t ≤ visits *
        (visitTime 3 n (SparseCountProgram.formulaBound n 3)
          threshold.length leafTime bound + 1) + 1 ∧
      BoundedEval (loop hR 3 leaf) t d e bound ∧
      Boundary (n := n) hR threshold ⟨[], rawCount F⟩ e ∧
      Transitions 3 (scheduleThreshold n) visits
        ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩ ⟨[], rawCount F⟩ ∧
      (visits : ℝ) ≤
        ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
        (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  have hM : 2 ≤ BinaryArithmetic.toNat threshold :=
    hthreshold.symm ▸ scheduleThreshold_ge n
  simp only [outerSpace] at houter
  obtain ⟨visits, t, e, ht, he, hfinal, htrace⟩ :=
    normalized_loop hR 3 threshold leaf F d leafTime parameterBound bound
      (by decide) hM hwidth hb hdimension hambient hparameterLength hambientLength
      hbound (by omega) (by omega) (by omega) (by omega) hleaf
  rw [hthreshold] at htrace
  have hs : 0 < scheduleScale n := by have := scheduleScale_ge n; omega
  have hv := Valid.normalize F hwidth
  have hsharp := DFSCompletedTree.completed_visits_reciprocal
    3 (scheduleScale n) (by decide) hs hv htrace
  exact ⟨visits, t, e, ht, he, hfinal, htrace, hsharp⟩



def preparedCommand (hR : 80 ≤ R) (leaf : Code R) : Code R :=
  .seq (lift hR ScheduledDFS.startup)
    (.seq (loop hR 3 leaf) (lift hR SparseDFSProgram.exportCount))

theorem prepared_execution (hR : 80 ≤ R) {n : Nat} (F : RawCNF n)
    (threshold : List Bool) (leaf : Code R) (d : Data R)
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
    (hleaf : LeafContract (n := n) hR 3 threshold parameterBound leaf leafTime bound) :
    ∃ visits t e, t ≤
      8 * (SparseCountProgram.encodeBody (ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F)).length + 16 +
      (visits * (visitTime 3 n (SparseCountProgram.formulaBound n 3)
        threshold.length leafTime bound + 1) + 1) +
      (2 * bound + 7 * (n + 1) + 11) + 2 ∧
      BoundedEval (preparedCommand hR leaf) t d e (1224 * bound + 7 * n + 19) ∧
      e.stacks 256 = binaryNat (rawCount F) ∧
      Transitions 3 (scheduleThreshold n) visits
        ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩ ⟨[], rawCount F⟩ ∧
      (visits : ℝ) ≤
        ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
        (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  obtain ⟨a0, ha, hb, hframe⟩ :=
    ScheduledDFS.startup_execution
      (ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F)
      threshold (project hR d) hbody hheader hthresholdPort hpending htotal hleft hright hleafEmpty hlow
  let a := install hR d a0
  have ha' := (lift_bounded_of_source hR d a0 ha).widen hstartup
  have hb' : Boundary hR threshold
      ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F,0⟩],0⟩ a := by
    change SparseDFSRefinement.Boundary threshold _ (project hR a)
    simpa only [a,project_install] using hb
  have hdim : a.stacks 264 = d.stacks 264 := by
    simpa only [a,install_stack,project_stacks] using hframe 264 (by simp)
  have hamb : a.stacks 267 = d.stacks 267 := by
    simpa only [a,install_stack,project_stacks] using hframe 267 (by simp)
  obtain ⟨visits, tl, b, htl, hl, hfinal, htrace, hsharp⟩ :=
    scheduled_execution hR F threshold leaf a leafTime parameterBound bound hwidth hthreshold hb'
      (by rw [hdim]; exact hdimension) (by rw [hamb]; exact hambient)
      (by rw [hdim]; exact hparameterLength) (by rw [hamb]; exact hambientLength)
      ha'.final_bound houter hleaf
  obtain ⟨te, e0, hte, he, hout⟩ :=
    ScheduledDFS.export_execution F threshold (project hR b) bound hfinal hl.final_bound
  let e := install hR b e0
  have he' := lift_bounded_of_source hR b e0 he
  have hwide : bound ≤ 1224 * bound + 7 * n + 19 := by omega
  have hwhole := (ha'.widen hwide).seq ((hl.widen hwide).seq he')
  refine ⟨visits, _, e, ?_, hwhole, ?_, htrace, hsharp⟩
  · omega
  · simpa only [e,install_stack] using hout


def rawBodyCommand (hR : 80 ≤ R) (leaf : Code R) : Code R :=
  .seq (lift hR ScheduledDFS.normalizeBody) (preparedCommand hR leaf)

theorem rawBody_execution (hR : 80 ≤ R) {n : Nat} (F : RawCNF n)
    (threshold : List Bool) (leaf : Code R) (d : Data R)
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
    (hleaf : LeafContract (n := n) hR 3 threshold parameterBound leaf leafTime bound) :
    ∃ visits t e, t ≤
      3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      (8 * SparseCountProgram.formulaBound n 3 + 16 +
        (visits * (visitTime 3 n (SparseCountProgram.formulaBound n 3)
          threshold.length leafTime bound + 1) + 1) +
        (2 * bound + 7 * (n + 1) + 11)) + 3 ∧
      BoundedEval (rawBodyCommand hR leaf) t d e (1224 * bound + 7 * n + 19) ∧
      e.stacks 256 = binaryNat (rawCount F) ∧
      Transitions 3 (scheduleThreshold n) visits
        ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩ ⟨[], rawCount F⟩ ∧
      (visits : ℝ) ≤
        ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
        (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  obtain ⟨tn, a0, htn, hn, hanorm, halow, haframe⟩ :=
    ScheduledDFS.normalizeBody_execution F (project hR d) hbody hlow
  let a := install hR d a0
  have hlen := SparseCountProgram.encodeBody_normalize_length_le F 3 hwidth
  have hbits := trace_dataBits (compiled ScheduledDFS.normalizeBody 256 256)
    (compiled_trace hn.eval 256 256)
  change stackBits a0.stacks ≤ stackBits d.stacks + tn at hbits
  have haStacks : a.stacks = a0.stacks := by
    funext i
    exact install_stack hR d a0 i
  have hastart : stackBits a.stacks +
      8 * (SparseCountProgram.encodeBody (ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F)).length + 16 ≤
      bound := by rw [haStacks]; omega
  have hframe (i : Fin 1220) (hi : 256 ≤ i.val) (hne : i ≠ 265) :
      a.stacks i = d.stacks i := by
    rw [haStacks]
    exact haframe i hi hne
  have hd := hframe 264 (by decide) (by decide)
  have hambFrame := hframe 267 (by decide) (by decide)
  obtain ⟨visits, tp, e, htp, hp, hout, htrace, hsharp⟩ :=
    prepared_execution hR F threshold leaf a leafTime parameterBound bound hwidth hthreshold
      (by rw [haStacks]; exact hanorm)
      ((hframe 258 (by decide) (by decide)).trans hheader)
      ((hframe 259 (by decide) (by decide)).trans hthresholdPort)
      ((hframe 257 (by decide) (by decide)).trans hpending)
      ((hframe 260 (by decide) (by decide)).trans htotal)
      ((hframe 261 (by decide) (by decide)).trans hleft)
      ((hframe 262 (by decide) (by decide)).trans hright)
      ((hframe 263 (by decide) (by decide)).trans hleafEmpty)
      (by rw [haStacks]; exact halow)
      (by rw [hd]; exact hdimension) (by rw [hambFrame]; exact hambient)
      (by rw [hd]; exact hparameterLength) (by rw [hambFrame]; exact hambientLength)
      hastart houter hleaf
  have hnwide := (lift_bounded_of_source hR d a0 hn).widen
    (show stackBits d.stacks + 3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 ≤
      1224 * bound + 7 * n + 19 by omega)
  refine ⟨visits, tn+1+tp, e, ?_, hnwide.seq hp, hout, htrace, hsharp⟩
  omega


#print axioms scheduled_execution
#print axioms prepared_execution
#print axioms rawBody_execution
end GIR.Complexity.RegisterDFS
