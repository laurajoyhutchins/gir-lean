import GIR.Complexity.Machine.RegisterDFSScheduled
import GIR.Complexity.Machine.ParameterBankPlacement
import GIR.Complexity.Machine.RawScheduledPreparation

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
      ∃ (M : List Bool) (visits t : Nat) (e : Data R), M.length ≤ K*(n+5)^3 ∧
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
  obtain ⟨tp,b,M,B,htp,hprep,hbits,hbbody,hbheader,hbambient,hbalen,
    hbM,hbB,hm,hB,hml,hbl,hblow,hframe⟩ :=
    raw_preparation_execution hR F d ParameterBankPlacement.command K
      (scheduleThreshold n) bound (hK n) hsource hbody hheader hambient
      h259 h264 hlow (by omega)
  have hstart : stackBits b.stacks +
      3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      8 * SparseCountProgram.formulaBound n 3 + 16 ≤ bound := by omega
  obtain ⟨visits,t,e,ht,he,hout,htrace,hsharp⟩ :=
    rawBody_execution hR F M leaf b leafTime (K*(n+5)^3) bound hwidth hm
      hbbody hbheader hbM
      ((hframe 257 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpending)
      ((hframe 260 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans htotal)
      ((hframe 261 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hleft)
      ((hframe 262 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hright)
      ((hframe 263 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hleafEmpty)
      hblow (by rw [hbB]; exact hB) hbambient
      (by rw [hbB]; exact hbl) (by omega)
      hstart (houter M hml) (hleaf M hm hml)
  have hwide := hprep.widen (show bound ≤ 1224*bound+7*n+19 by omega)
  exact ⟨M,visits,tp+t,e,hml,by omega,hwide.seq he,hout,htrace,hsharp⟩


#print axioms raw_execution
end GIR.Complexity.RegisterDFS
