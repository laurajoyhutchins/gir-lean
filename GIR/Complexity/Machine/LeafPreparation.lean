import GIR.Complexity.Machine.LeafRestore
import GIR.Complexity.Machine.LeafReduction

/-! Charged occurrence reduction and workspace cleanup, independent of DFS traversal. -/
namespace GIR.Complexity.LeafMultiplicity
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open GIR.SAT.Occurrence
open GIR.Complexity.RegisterDFS (BoundedEval)

private abbrev Data := RegisterDFS.Data 80
private abbrev Code := RegisterDFS.Code 80

/-- Clear every low port except the three actual reducer outputs. This
is a charged machine operation, not a proof-state reset. -/
def producerScratch : List (Fin 1220) :=
  LeafCleanup.lowPorts.filter (fun i => i != 66 && i != 86 && i != 95)

def prepare : Code := .seq LeafReduction.command (LeafCleanup.clearPorts producerScratch)

structure Prepared {n : Nat} (F : RawCNF n) (original d : Data) : Prop where
  formula : d.stacks 95 = OccurrenceReductionMachine.encodeFormula (reduce n (source F)).formula
  markers : d.stacks 86 = UnusedHeaderBoundary.markers n (source F) ++ [false]
  dimension : d.stacks 66 = List.replicate (2*(reduce n (source F)).n) true
  scratch : ∀ i, i.val < 256 → i ≠ 66 → i ≠ 86 → i ≠ 95 → d.stacks i = []
  frame : ∀ i, 256 ≤ i.val → d.stacks i = original.stacks i

theorem prepare_execution {n : Nat} (F : RawCNF n) (d : Data) (bound : Nat)
    (hbody : d.stacks 265 = SparseCountProgram.encodeBody F)
    (hheader : d.stacks 258 = Encoding.encodeNat n)
    (hlow : ∀ i, i.val < 256 → d.stacks i = [])
    (hbound : ∀ i, (d.stacks i).length ≤ bound)
    (hroom : LeafReduction.inputLength F+LeafReduction.allowance F ≤ bound) :
    ∃ t e, t ≤ LeafReduction.allowance F+(2*bound+3)*producerScratch.length ∧
      BoundedEval prepare t d e bound ∧ Prepared F d e := by
  obtain ⟨tr,a,htr,ha,hf,hm,hd,hframe⟩ :=
    LeafReduction.execution F d bound hbody hheader hlow hbound hroom
  obtain ⟨tc,htc,e,hc0,hclear,hpreserve⟩ :=
    LeafCleanup.clearPorts_bounded producerScratch a bound ha.final_bound
  refine ⟨tr+tc,e,by omega,ha.seq hc0,?_⟩
  constructor
  · exact (hpreserve 95 (by simp [producerScratch])).trans hf
  · exact (hpreserve 86 (by simp [producerScratch])).trans hm
  · exact (hpreserve 66 (by simp [producerScratch])).trans hd
  · intro i hi h66 h86 h95
    apply hclear
    simp [producerScratch,LeafCleanup.mem_lowPorts,hi,h66,h86,h95]
  · intro i hi
    have hn : i ∉ producerScratch := by
      intro h
      have hh := (LeafCleanup.mem_lowPorts i).mp (List.mem_filter.mp h).1
      omega
    exact (hpreserve i hn).trans (hframe i hi)

#print axioms prepare_execution
end GIR.Complexity.LeafMultiplicity
