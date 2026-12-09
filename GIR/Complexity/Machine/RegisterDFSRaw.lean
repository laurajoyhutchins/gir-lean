import GIR.Complexity.Machine.RegisterDFSScheduled
import GIR.Complexity.Machine.ParameterBankPlacement

/-! The raw external input and scheduled parameter producer are unchanged.
Their measured finite tables execute on the fixed controller subbank; the
wide traversal invokes the native leaf and never narrows its registers. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSRefinement
open ScheduledDFS (rawInputWord outerSpace)

variable {R : Nat}

def rawCommand (hR : 80 ≤ R) (leaf : Code R) : Code R :=
  .seq (lift hR ParameterBankPlacement.preparation) (rawBodyCommand hR leaf)

theorem raw_execution (hR : 80 ≤ R) :
    ∃ K : Nat, ∀ n (F : RawCNF n) (leaf : Code R) (d : Data R)
      (leafTime bound : Nat),
      (∀ C ∈ F, C.length ≤ 3) →
      d.stacks 256 = rawInputWord F →
      d.stacks 265 = [] → d.stacks 258 = [] → d.stacks 267 = [] →
      d.stacks 259 = [] → d.stacks 264 = [] →
      d.stacks 257 = [] → d.stacks 260 = [] →
      d.stacks 261 = [] → d.stacks 262 = [] → d.stacks 263 = [] →
      (∀ i, i.val < 256 → d.stacks i = []) →
      stackBits d.stacks + RawInputDFS.preparationTime F + K*(n+5)^3 +
        3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
        8 * SparseCountProgram.formulaBound n 3 + 16 ≤ bound →
      (∀ M : List Bool, M.length ≤ K*(n+5)^3 →
        outerSpace n F.length M.length ≤ bound) →
      (∀ M : List Bool, BinaryArithmetic.toNat M = scheduleThreshold n →
        M.length ≤ K*(n+5)^3 →
        LeafContract (n := n) hR 3 M (K*(n+5)^3) leaf leafTime bound) →
      ∃ M visits t e, M.length ≤ K*(n+5)^3 ∧
        t ≤ RawInputDFS.preparationTime F + K*(n+5)^3 +
          (3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
            (8 * SparseCountProgram.formulaBound n 3 + 16 +
              (visits * (visitTime 3 n (SparseCountProgram.formulaBound n 3)
                M.length leafTime bound + 1) + 1) +
              (2 * bound + 7 * (n + 1) + 11))) + 4 ∧
        BoundedEval (rawCommand hR leaf) t d e (1224*bound+7*n+19) ∧
        e.stacks 256 = binaryNat (rawCount F) ∧
        Transitions 3 (scheduleThreshold n) visits
          ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩
          ⟨[], rawCount F⟩ ∧
        (visits : ℝ) ≤
          ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
          (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  obtain ⟨K,hK⟩ := ParameterBankPlacement.execution
  refine ⟨K,?_⟩
  intro n F leaf d leafTime bound hwidth hsource hbody hheader hambient
    h259 h264 hpending htotal hleft hright hleafEmpty hlow hsetup houter hleaf
  obtain ⟨tp,a,htp,hp,habody,haheader,haambient,halen,halow,haframe⟩ :=
    RawInputDFS.preparation_execution F (project hR d) hsource hbody hheader hambient hlow
  obtain ⟨tb,b0,M,B,hb,htb,hbM,hbB,hm,hB,hml,hbl,hblow,hbframe⟩ :=
    hK n a haambient halen
      ((haframe 259 (by decide) (by decide) (by decide) (by decide)).trans h259)
      ((haframe 264 (by decide) (by decide) (by decide) (by decide)).trans h264)
      halow
  have hprep : Eval ParameterBankPlacement.preparation (tp+tb) (project hR d) b0 := hp.seq hb
  let b := install hR d b0
  have hbStacks : b.stacks = b0.stacks := by
    funext i
    exact install_stack hR d b0 i
  have hbits := trace_dataBits (compiled ParameterBankPlacement.preparation 256 256)
    (compiled_trace hprep 256 256)
  change stackBits b0.stacks ≤ stackBits d.stacks + (tp+tb) at hbits
  have hstart : stackBits b.stacks +
      3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      8 * SparseCountProgram.formulaBound n 3 + 16 ≤ bound := by rw [hbStacks]; omega
  have hframe (i : Fin 1220) (hi : 256 ≤ i.val) (h1 : i ≠ 259) (h2 : i ≠ 264)
      (h3 : i ≠ 265) (h4 : i ≠ 258) (h5 : i ≠ 267) :
      b.stacks i = d.stacks i :=
    by rw [hbStacks]; exact (hbframe i hi h1 h2).trans (haframe i hi h3 h4 h5)
  have hba : b.stacks 267 = a.stacks 267 := by
    rw [hbStacks]
    exact hbframe 267 (by decide) (by decide) (by decide)
  obtain ⟨visits,t,e,ht,he,hout,htrace,hsharp⟩ :=
    rawBody_execution hR F M leaf b leafTime (K*(n+5)^3) bound hwidth hm
      (by rw [hbStacks]; exact (hbframe 265 (by decide) (by decide) (by decide)).trans habody)
      (by rw [hbStacks]; exact (hbframe 258 (by decide) (by decide) (by decide)).trans haheader)
      (by rw [hbStacks]; exact hbM)
      ((hframe 257 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpending)
      ((hframe 260 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans htotal)
      ((hframe 261 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hleft)
      ((hframe 262 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hright)
      ((hframe 263 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hleafEmpty)
      (by rw [hbStacks]; exact hblow) (by rw [hbStacks,hbB]; simpa using hB) (by rw [hba]; exact haambient)
      (by rw [hbStacks,hbB]; exact hbl) (by rw [hba]; omega)
      hstart (houter M hml) (hleaf M hm hml)
  have hpreBound : DFSVisit.BoundedEval ParameterBankPlacement.preparation (tp+tb)
      (project hR d) b0 (1224*bound+7*n+19) := by
    refine ⟨hprep,?_⟩
    intro p q hpq hq i
    have hg := trace_dataBits (compiled ParameterBankPlacement.preparation 256 256) hq
    change stackBits q.stacks ≤ stackBits d.stacks + p at hg
    have hi : (q.stacks i).length ≤ stackBits q.stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((q.stacks j).length))
        (Finset.mem_univ i)
    omega
  exact ⟨M,visits,tp+tb+1+t,e,hml,by omega,
    (lift_bounded_of_source hR d b0 hpreBound).seq he,hout,htrace,hsharp⟩


#print axioms raw_execution
end GIR.Complexity.RegisterDFS
