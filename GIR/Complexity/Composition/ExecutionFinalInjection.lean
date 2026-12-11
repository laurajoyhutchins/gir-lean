import GIR.Complexity.Composition.ExecutionDFSUniform
import GIR.Complexity.Composition.PolyTFinalTheorem

/-! Alternative uniform-runtime proof for the SAME frozen named machine.
The fixed compiler and semantic transport are reused. The typed time
witness is reconstructed from independent event addresses, rather than
using concreteCounter_runs_uniform or wordCounter_narrow. This is not a
second compiler verification. -/
namespace GIR.Complexity.PolyTDFS
open Groundwork Stepped PolyTScheduledWidth PolyTSparsificationSyntax
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

theorem concreteCounter_raw_runs_via_injection :
    ∃ K d : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ (a : Ambient) (F : RawCNF a.length), (∀ C ∈ F, C.length ≤ 3) →
        concreteCounter.Runs (a,GIR.SAT.Sparsification.toGIR F)
          (K*(a.length+2)^d*2^(H a.length)) (K*(a.length+2)^d*2^(H a.length)) (rawCount F) := by
  obtain ⟨K,d,H,hH,hr⟩ := concreteCounter_runs_via_injection
  refine ⟨K,d,H,hH,?_⟩
  intro a F hw
  exact hr a (encodeRaw F) (ExecCNF.formulaSet F) (represented_encodeRaw F) (formulaSet_width_le F hw)


end GIR.Complexity.PolyTDFS

namespace GIR.Complexity.PolyTContractCounter
open Groundwork Stepped GIR.Contract.V1
open GIR.Complexity.ContractInput GIR.Complexity.RawCounter GIR.Complexity.ContractGIRBridge
open GIR.Complexity.PolyTDFS
open GIR.Complexity.PolyTUniformHost
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem left_run_injection {z : concreteCounter.σ} {T S b : Nat}
    (h : concreteCounter.Reaches S b z T) : wordCounter.Reaches (S+1) b (.inl z) T := by
  induction h with
  | halt ho hs => exact .halt ho (Nat.succ_le_succ hs)
  | step ho hs _ ih => exact .step ho (Nat.succ_le_succ hs) ih

private theorem body_transport_injection (K d : Nat) (H : Nat → Nat)
    (hr : ∀ (a : List Unit) (F : OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.RawCNF a.length),
      (∀ C ∈ F, C.length ≤ 3) →
        concreteCounter.Runs (a,GIR.SAT.Sparsification.toGIR F)
          (K*(a.length+2)^d*2^(H a.length)) (K*(a.length+2)^d*2^(H a.length))
          (OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.rawCount F))
    (a : List Unit) (F : CNF) (ha : a.length = F.n) (hw : width3 F) :
    concreteCounter.Runs (a,(raw F).2)
      (K*(F.n+2)^d*2^(H F.n)) (K*(F.n+2)^d*2^(H F.n)) (cnfCount F) := by
  rcases F with ⟨n,cs⟩
  change a.length = n at ha
  subst n
  rw [← input_eq, ← count_eq]
  exact hr a (girInput ⟨a.length,cs⟩) (gir_width _ hw)

-- The typed input is transported only in the proof, not in the executable.
theorem wordCounter_narrow_via_injection : ∃ K d : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
    ∀ F : CNF, width3 F → ∃ T S,
      wordCounter.Runs (encodeCNF F) T S (cnfCount F) ∧
      T ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n) ∧
      S ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n) := by
  obtain ⟨K,d,H,hH,hr⟩ := concreteCounter_raw_runs_via_injection
  refine ⟨K+1,d,H,hH,?_⟩
  intro F hw
  have hbody := body_transport_injection K d H hr (ambient (encodeCNF F)) F (ambient_length F) hw
  have he : entry (encodeCNF F) = (ambient (encodeCNF F),(raw F).2) := by simp [entry,parse_exact]
  rw [← he] at hbody
  let B := K*(F.n+2)^d*2^(H F.n)
  refine ⟨B,B+1,?_,?_,?_⟩
  · change wordCounter.Reaches _ _ (if narrow (parse (encodeCNF F)) then .inl (concreteCounter.init (entry (encodeCNF F))) else .inr (wide.init (parse (encodeCNF F)))) _
    rw [parse_exact, (narrow_exact F).mpr hw]
    exact left_run_injection hbody
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
  · have hp : 1 ≤ (F.n+(encodeCNF F).length+3)^d*2^(H F.n) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
    have hb : B ≤ K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    omega


#print axioms wordCounter_narrow_via_injection
end GIR.Complexity.PolyTContractCounter

namespace GIR.Complexity.PolyTFinalTheorem
open Groundwork GIR.Contract.V1 PolyTContractCounter PolyTFrozenLowering

theorem theMachine_accepts_via_injection : Accepts theMachine := by
  obtain ⟨c,hlower⟩ := Classical.choose_spec concrete_lowering
  obtain ⟨K,d,H,hH,hwidth⟩ := wordCounter_narrow_via_injection
  exact FinalAcceptance.accepts_of_runs wordCounter theMachine K d c H H hH hH
    hwidth wordCounter_wide (fun F T S b h => hlower (encodeCNF F) T S b h)

#print axioms theMachine_accepts_via_injection
end GIR.Complexity.PolyTFinalTheorem
