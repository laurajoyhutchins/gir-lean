import GIR.Complexity.Composition.PolyTDFSResources

/-! Named concrete algorithm and its certificate, with raw typed input
and no semantic representation premise remaining on the public theorem. -/
namespace GIR.Complexity.PolyTDFS
open Groundwork Stepped PolyTScheduledWidth PolyTSparsificationSyntax
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

abbrev sparsifiedCounter : Stepped Input Nat := counter PolyTLeafRun.geographicLeaf

@[instance_reducible] noncomputable def sparsifiedCounterCompiler : IsPolyT sparsifiedCounter := by
  letI := PolyTLeafRun.geographicLeafCompiler
  exact counterCompiler PolyTLeafRun.geographicLeaf

theorem sparsifiedCounter_exact_subexponential_on_rawCNF :
    UniformSubexponentialResources fun bound =>
      ∀ (a : Ambient) (F : RawCNF a.length),
        (∀ C ∈ F, C.length ≤ 3) →
        sparsifiedCounter.Runs (a, GIR.SAT.Sparsification.toGIR F)
          (bound a.length (a.length + 2)) (bound a.length (a.length + 2))
          (rawCount F) := by
  obtain ⟨K,d,H,hH,hr⟩ := sparsifiedCounter_exact_subexponential
  refine ⟨K,d,H,hH,?_⟩
  intro a F hw
  exact hr a (encodeRaw F) (ExecCNF.formulaSet F) (represented_encodeRaw F) (formulaSet_width_le F hw)

#print axioms sparsifiedCounterCompiler
#print axioms sparsifiedCounter_exact_subexponential_on_rawCNF
end GIR.Complexity.PolyTDFS
