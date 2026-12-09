import GIR.Complexity.Machine.GeographicAccumulator

/-! Canonical input/output and local space for the actual signed callback.
This does not claim that the surrounding parser already supplies its inputs. -/
namespace GIR.Complexity.AccumulatorExecution
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls GeographicAccumulator

/-- Exact local data representation, including canonical zero and clean scratch. -/
def represents (d : Data) (a : SignedTotals) : Prop :=
  d.stacks 0 = binaryNat a.positive ∧ d.stacks 1 = binaryNat a.negative

theorem represents_totals (d : Data) (a : SignedTotals) (h : represents d a) :
    totals d = a := by
  rcases h with ⟨hp,hq⟩
  cases a
  simp [totals,hp,hq,binaryNat_value]

/-- Canonical representation is stronger than equality of the signed readout. -/
theorem command_canonical (d : Data) (a : SignedTotals) (m : Nat)
    (h : represents d a) (hm : d.stacks 2 = binaryNat m) (hc : d.stacks 3 = []) :
    ∃ t e, Eval command t d e ∧
      t ≤ 33*(max (max (d.stacks 0).length (d.stacks 1).length)
        (d.stacks 2).length+1)+32 ∧
      represents e (a.push (d.regs 7) m) ∧ e.stacks 2 = [] ∧ e.stacks 3 = [] := by
  obtain ⟨hp,hq⟩ := h
  cases hs : d.regs 7 with
  | false =>
    obtain ⟨t,e,he,ht,h0,h1,h2,h3⟩ := callBucket_eval false d hc
    change t ≤ 33*(max (d.stacks 0).length (d.stacks 2).length+1)+31 at ht
    change e.stacks 0 = binaryNat (CounterPrograms.value (d.stacks 0)+CounterPrograms.value (d.stacks 2)) at h0
    change e.stacks 1 = d.stacks 1 at h1
    have hbound : max (d.stacks 0).length (d.stacks 2).length ≤
        max (max (d.stacks 0).length (d.stacks 1).length) (d.stacks 2).length := by omega
    refine ⟨t+1,e,.ite_false hs he,by omega,?_,h2,h3⟩
    simp [represents,SignedTotals.push,h0,h1,hp,hq,hm,binaryNat_value]
  | true =>
    obtain ⟨t,e,he,ht,h1,h0,h2,h3⟩ := callBucket_eval true d hc
    change t ≤ 33*(max (d.stacks 1).length (d.stacks 2).length+1)+31 at ht
    change e.stacks 1 = binaryNat (CounterPrograms.value (d.stacks 1)+CounterPrograms.value (d.stacks 2)) at h1
    change e.stacks 0 = d.stacks 0 at h0
    have hbound : max (d.stacks 1).length (d.stacks 2).length ≤
        max (max (d.stacks 0).length (d.stacks 1).length) (d.stacks 2).length := by omega
    refine ⟨t+1,e,.ite_true hs he,by omega,?_,h2,h3⟩
    simp [represents,SignedTotals.push,h0,h1,hp,hq,hm,binaryNat_value]


#print axioms AccumulatorExecution.command_canonical
end GIR.Complexity.AccumulatorExecution
