import GIR.Complexity.Machine.ScheduledDFS
import GIR.Complexity.Machine.RawInputPreparation
import GIR.Complexity.Machine.MeasuredMultiplicity

/-! Physical composition boundaries for the raw DFS entry and occurrence
multiplicity. All commands are fixed sequences of existing finite programs.
The raw DFS entry still requires the actual threshold and dimension words
and a measured leaf contract. The multiplicity adapter requires the
producer's marker word and the reduced counter's canonical result. -/
namespace GIR.Complexity.RawInputDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSProgram SparseDFSRefinement DFSVisit
open ScheduledDFS

def command (leaf : Code) : Code := .seq preparation (rawBodyCommand leaf)

/-- One trace from external raw input through normalization and the native
DFS export. Parameter words and the physical leaf are deliberately still
premises; the input loading and ambient conversion are now charged. -/
theorem execution {n : Nat} (F : RawCNF n)
    (threshold : List Bool) (leaf : Code) (d : Data)
    (leafTime parameterBound bound : Nat)
    (hwidth : ∀ C ∈ F, C.length ≤ 3)
    (hthreshold : BinaryArithmetic.toNat threshold = scheduleThreshold n)
    (hsource : d.stacks 256 = rawInputWord F)
    (hbody : d.stacks 265 = []) (hheader : d.stacks 258 = [])
    (hambient : d.stacks 267 = [])
    (hthresholdPort : d.stacks 259 = threshold)
    (hpending : d.stacks 257 = []) (htotal : d.stacks 260 = [])
    (hleft : d.stacks 261 = []) (hright : d.stacks 262 = [])
    (hleafEmpty : d.stacks 263 = [])
    (hlow : ∀ i, i.val < 256 → d.stacks i = [])
    (hdimension : BinaryArithmetic.toNat (d.stacks 264) =
      4 * BinaryArithmetic.toNat threshold ^ (3 - 1))
    (hparameterLength : (d.stacks 264).length ≤ parameterBound)
    (hsetup : stackBits d.stacks + preparationTime F +
      3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      8 * SparseCountProgram.formulaBound n 3 + 16 ≤ bound)
    (houter : outerSpace n F.length threshold.length ≤ bound)
    (hleaf : LeafContract (n := n) 3 threshold parameterBound leaf leafTime bound) :
    ∃ visits t e, t ≤ preparationTime F +
      (3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
        (8 * SparseCountProgram.formulaBound n 3 + 16 +
          (visits * (visitTime 3 n (SparseCountProgram.formulaBound n 3)
            threshold.length leafTime bound + 1) + 1) +
          (2 * bound + 7 * (n + 1) + 11))) ∧
      BoundedEval (command leaf) t d e (1224 * bound + 7 * n + 19) ∧
      e.stacks 256 = binaryNat (rawCount F) ∧
      Transitions 3 (scheduleThreshold n) visits
        ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩
        ⟨[], rawCount F⟩ ∧
      (visits : ℝ) ≤
        ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
        (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  obtain ⟨tp,a,htp,hp,habody,haheader,haambient,halen,halow,hframe⟩ :=
    preparation_execution F d hsource hbody hheader hambient hlow
  have hbits := trace_dataBits (compiled preparation 256 256)
    (compiled_trace hp 256 256)
  change stackBits a.stacks ≤ stackBits d.stacks + tp at hbits
  have hstart : stackBits a.stacks +
      3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      8 * SparseCountProgram.formulaBound n 3 + 16 ≤ bound := by omega
  have hd := hframe 264 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨visits,t,e,ht,he,hout,htrace,hsharp⟩ :=
    rawBody_execution F threshold leaf a leafTime parameterBound bound hwidth hthreshold
      habody haheader
      ((hframe 259 (by decide) (by decide) (by decide) (by decide)).trans hthresholdPort)
      ((hframe 257 (by decide) (by decide) (by decide) (by decide)).trans hpending)
      ((hframe 260 (by decide) (by decide) (by decide) (by decide)).trans htotal)
      ((hframe 261 (by decide) (by decide) (by decide) (by decide)).trans hleft)
      ((hframe 262 (by decide) (by decide) (by decide) (by decide)).trans hright)
      ((hframe 263 (by decide) (by decide) (by decide) (by decide)).trans hleafEmpty)
      halow (by rw [hd]; exact hdimension) haambient
      (by rw [hd]; exact hparameterLength) (halen.trans (by omega))
      hstart houter hleaf
  have hpBound : BoundedEval preparation tp d a (1224 * bound + 7*n + 19) := by
    refine ⟨hp, ?_⟩
    intro p c hpt hc i
    have hg := trace_dataBits (compiled preparation 256 256) hc
    change stackBits c.stacks ≤ stackBits d.stacks + p at hg
    have hi : (c.stacks i).length ≤ stackBits c.stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((c.stacks j).length))
        (Finset.mem_univ i)
    omega
  exact ⟨visits,tp+t,e,by omega,hpBound.seq he,hout,htrace,hsharp⟩

#print axioms preparation_execution
#print axioms execution
end GIR.Complexity.RawInputDFS
