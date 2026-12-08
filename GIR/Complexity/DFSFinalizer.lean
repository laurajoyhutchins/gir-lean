import GIR.Complexity.SignedFinalizer
import GIR.Complexity.FinalizationWidth
import GIR.Complexity.FinalizerPorts
import GIR.Complexity.FinalizerStackFrame
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DFSVisit

/-! Relocate the *final stage* into the actual DFS state. This is not the
complete leaf: its preloaded buckets and headers must be produced by the
earlier geographic and occurrence stages, and the signed count must be
proved exact on admitted leaves. No persistent header is consumed here. -/
namespace GIR.Complexity.DFSFinalizer
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open BitProgram StructuredCalls SparseDFSProgram
open FinalizerPorts

def regPort : Fin 8 ↪ Fin 80 := registers 8 (by decide)
def ports : Fin 10 ↪ Fin 1220 :=
  ⟨stackPort, fun h => stackPort_injective _ _ h⟩

def command : Code :=
  .call (ProgramLinking.liftProgram SignedFinalizer.program regPort ports)

private theorem off_persistent (i : Fin 1220) (hi : i ∈ persistent) :
    ¬ ∃ j, ports j = i := by
  rintro ⟨j,rfl⟩
  exact stackPort_persistent j hi

private theorem off_scratch : ¬ ∃ j, ports j = 30 := by
  rintro ⟨j,hj⟩
  exact stackPort_scratch j hj

/-- A single finite call in the real DFS state, conditional on its local
input contract and the earlier count-correctness obligation. The prefix
bound uses the local instruction allowance, never the outer DFS runtime. -/
theorem execution {n : Nat} (F : RawCNF n) (m B W frameBound : Nat)
    (d : Data) (p q : List Bool) (hm : m ≤ n)
    (hproject : projectState regPort ports d =
      SignedFinalizer.state (d.regs ∘ regPort) p q []
        (List.replicate n true ++ [false]) (List.replicate m true ++ [false]))
    (hp : p = [false] ∨ ∃ xs : List Bool, p = xs ++ [true])
    (hq : q = [false] ∨ ∃ xs : List Bool, q = xs ++ [true])
    (hmass : BinaryArithmetic.toNat p + BinaryArithmetic.toNat q ≤ 2^B)
    (hcount : 2^(n-m)*(BinaryArithmetic.toNat p-BinaryArithmetic.toNat q) = rawCount F)
    (hlocal : ∀ i, ((projectState regPort ports d).stacks i).length ≤ W)
    (hframe : ∀ i, (d.stacks i).length ≤ frameBound)
    (hclean : d.stacks 30 = []) :
    let T := 234*B+6*n+378
    ∃ t ≤ T, ∃ e,
      DFSVisit.BoundedEval command t d e (max frameBound (W+T)) ∧
      DFSVisit.LeafDone F d e := by
  let a := projectState regPort ports d
  obtain ⟨b,⟨t,ht,htrace⟩,hout,_,_⟩ :=
    SignedFinalizer.program_runs n m (d.regs ∘ regPort) p q [] [] hm
  change Trace SignedFinalizer.program t
    ((SignedFinalizer.state (d.regs ∘ regPort) p q []
      (List.replicate n true ++ [false]) (List.replicate m true ++ [false])).withPC
        (some SignedFinalizer.program.entry)) (b.withPC none) at htrace
  rw [← hproject] at htrace
  have hT := FinalizationWidth.finalization_time p q B n t hp hq hmass ht
  have hsource : ∀ j c, j ≤ t →
      Trace SignedFinalizer.program j (a.withPC (some SignedFinalizer.program.entry)) c →
      ∀ i, (c.stacks i).length ≤ W+(234*B+6*n+378) := by
    intro j c hj hc i
    have hg := FinalizerStackFrame.trace_stack_growth SignedFinalizer.program i hc
    have hw := hlocal i
    omega
  let e := embedState regPort ports d b
  have hstart : embedState regPort ports d a = d :=
    embedState_project regPort ports d regPort.injective ports.injective
  have he := eval_call_lifted SignedFinalizer.program regPort ports d
    regPort.injective ports.injective htrace
  change Eval command t (embedState regPort ports d a) e at he
  have hspace := StructuredSpace.liftProgram_stack_bound SignedFinalizer.program
    regPort ports (d.withPC none) regPort.injective ports.injective
    htrace hsource hframe
  have hbounded : DFSVisit.BoundedEval command t
      (embedState regPort ports d a) e (max (W+(234*B+6*n+378)) frameBound) := by
    refine ⟨he,?_⟩
    cases he with
    | call routine hr =>
      apply StructuredSpace.call_stack_bound
        (ProgramLinking.liftProgram SignedFinalizer.program regPort ports)
        (compiled command 256 256) (siteAddress command) (exitAddress command)
        (compiled_site command 256 256) hr
      simpa only [ProgramLinking.embedCfg, ProgramLinking.relocatePc, embedState,
        StructuredProgram.State.withPC, id_eq] using hspace
  rw [hstart, max_comm] at hbounded
  refine ⟨t,hT,e,hbounded,?_⟩
  constructor
  · change e.stacks (ports 2) = _
    rw [embedState_stack regPort ports d b ports.injective, hout, hcount]
  · change (embedState regPort ports d b).stacks 30 = []
    exact (embedState_stack_frame regPort ports d b 30 off_scratch).trans hclean
  · intro i hi
    exact embedState_stack_frame regPort ports d b i (off_persistent i hi)

#print axioms execution
end GIR.Complexity.DFSFinalizer
