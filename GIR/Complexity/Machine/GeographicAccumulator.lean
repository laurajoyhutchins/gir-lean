import GIR.Complexity.Representation.SignedTotals
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseAccumulatorProgram

/-! Reuse the measured canonical unsigned accumulator as a signed-sum
callback. Four fixed stacks hold positive total, negative total, incoming
magnitude and empty scratch. Register seven contains the incoming sign.
This is a preloaded callback, not the polynomial parser or complete leaf. -/
namespace GIR.Complexity
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls

namespace GeographicAccumulator
abbrev Data := StructuredProgram.State 8 4
abbrev Code := Cmd 8 4
open SparseCountProgram

def bucket (neg : Bool) : Fin 4 := if neg then 1 else 0
def ports (neg : Bool) : Fin 3 → Fin 4 := ![bucket neg,2,3]

theorem ports_injective (neg : Bool) : Function.Injective (ports neg) := by
  cases neg <;> decide

def callBucket (neg : Bool) : Code :=
  .call (ProgramLinking.liftProgram Accumulator.program id (ports neg))

def command : Code := .ite 7 (callBucket true) (callBucket false)

def totals (d : Data) : SignedTotals :=
  ⟨CounterPrograms.value (d.stacks 0),CounterPrograms.value (d.stacks 1)⟩

/-- All local input words are data; the port map is chosen by one Boolean
branch. The other bucket is framed by the recovered relocation theorem. -/
theorem callBucket_eval (neg : Bool) (d : Data) (hclean : d.stacks 3 = []) :
    ∃ t e, Eval (callBucket neg) t d e ∧
      t ≤ 33*(max (d.stacks (bucket neg)).length (d.stacks 2).length+1)+31 ∧
      e.stacks (bucket neg) = binaryNat
        (CounterPrograms.value (d.stacks (bucket neg))+CounterPrograms.value (d.stacks 2)) ∧
      e.stacks (bucket (!neg)) = d.stacks (bucket (!neg)) ∧
      e.stacks 2 = [] ∧ e.stacks 3 = [] := by
  let a := Accumulator.state d.regs (d.stacks (bucket neg)) (d.stacks 2)
  obtain ⟨b,⟨t,ht,hr⟩,h0,h1,h2⟩ :=
    Accumulator.program_runs d.regs (d.stacks (bucket neg)) (d.stacks 2)
  have hstart : embedState id (ports neg) d a = d := by
    apply embedState_eq_of_ports id (ports neg) d d a Function.injective_id (ports_injective neg)
    · intro i; rfl
    · intro i hi; rfl
    · intro i
      fin_cases i
      · rfl
      · rfl
      · exact hclean
    · intro i hi; rfl
  have hcall := eval_call_lifted Accumulator.program id (ports neg) d
    Function.injective_id (ports_injective neg) hr
  change Eval (callBucket neg) t (embedState id (ports neg) d a)
    (embedState id (ports neg) d b) at hcall
  rw [hstart] at hcall
  refine ⟨t,_,hcall,ht,?_,?_,?_,?_⟩
  · exact (embedState_stack id (ports neg) d b (ports_injective neg) 0).trans h0
  · apply embedState_stack_frame
    cases neg <;> decide
  · exact (embedState_stack id (ports neg) d b (ports_injective neg) 1).trans h1
  · exact (embedState_stack id (ports neg) d b (ports_injective neg) 2).trans h2

theorem binaryNat_value (n : Nat) : CounterPrograms.value (binaryNat n) = n := by
  rw [← CanonicalWordProgram.ofDigits_eq_value,binaryNat_decode]

/-- Exact signed contribution and a linear actual instruction bound.
The non-selected bucket is preserved; the selected bucket is canonical.
The sign register is read before the arithmetic subroutine runs. -/
theorem command_eval (d : Data) (hclean : d.stacks 3 = []) :
    ∃ t e, Eval command t d e ∧
      t ≤ 33*(max (max (d.stacks 0).length (d.stacks 1).length)
        (d.stacks 2).length+1)+32 ∧
      totals e = (totals d).push (d.regs 7) (CounterPrograms.value (d.stacks 2)) ∧
      e.stacks 2 = [] ∧ e.stacks 3 = [] := by
  cases hs : d.regs 7 with
  | false =>
    obtain ⟨t,e,he,ht,h0,h1,h2,h3⟩ := callBucket_eval false d hclean
    have hbound : max (d.stacks 0).length (d.stacks 2).length ≤
        max (max (d.stacks 0).length (d.stacks 1).length) (d.stacks 2).length := by omega
    refine ⟨t+1,e,.ite_false hs he,?_,?_,h2,h3⟩
    · change t ≤ 33*(max (d.stacks 0).length (d.stacks 2).length+1)+31 at ht
      omega
    · change e.stacks 0 = _ at h0
      change e.stacks 1 = d.stacks 1 at h1
      simp [totals,SignedTotals.push,bucket,h0,h1,binaryNat_value]
  | true =>
    obtain ⟨t,e,he,ht,h1,h0,h2,h3⟩ := callBucket_eval true d hclean
    have hbound : max (d.stacks 1).length (d.stacks 2).length ≤
        max (max (d.stacks 0).length (d.stacks 1).length) (d.stacks 2).length := by omega
    refine ⟨t+1,e,.ite_true hs he,?_,?_,h2,h3⟩
    · change t ≤ 33*(max (d.stacks 1).length (d.stacks 2).length+1)+31 at ht
      omega
    · change e.stacks 1 = _ at h1
      change e.stacks 0 = d.stacks 0 at h0
      simp [totals,SignedTotals.push,bucket,h0,h1,binaryNat_value]

/-- Generalize the old canonical accumulator boundary to padded incoming
magnitudes. The existing call already handles these without a parser. -/
theorem command_padded (d : Data)
    (a : SignedTotals) (m : Nat)
    (hp : d.stacks 0 = binaryNat a.positive)
    (hn : d.stacks 1 = binaryNat a.negative)
    (hm : CounterPrograms.value (d.stacks 2) = m)
    (hc : d.stacks 3 = []) :
    ∃ t e, Eval command t d e ∧
      t ≤ 33*(max (max (d.stacks 0).length (d.stacks 1).length)
        (d.stacks 2).length+1)+32 ∧
      e.stacks 0 = binaryNat (a.push (d.regs 7) m).positive ∧
      e.stacks 1 = binaryNat (a.push (d.regs 7) m).negative ∧
      e.stacks 2 = [] ∧ e.stacks 3 = [] := by
  cases h : d.regs 7 with
  | false =>
    obtain ⟨t,e,he,ht,h0,h1,h2,h3⟩ :=
      callBucket_eval false d hc
    change t ≤ 33*(max (d.stacks 0).length (d.stacks 2).length+1)+31 at ht
    change e.stacks 0 = binaryNat (CounterPrograms.value (d.stacks 0)+CounterPrograms.value (d.stacks 2)) at h0
    change e.stacks 1 = d.stacks 1 at h1
    have hb : max (d.stacks 0).length (d.stacks 2).length ≤
        max (max (d.stacks 0).length (d.stacks 1).length) (d.stacks 2).length := by omega
    refine ⟨t+1,e,.ite_false h he,by omega,?_,?_,h2,h3⟩
    · simpa [SignedTotals.push,h,hp,hm,binaryNat_value] using h0
    · simpa [SignedTotals.push,h,hn] using h1
  | true =>
    obtain ⟨t,e,he,ht,h1,h0,h2,h3⟩ :=
      callBucket_eval true d hc
    change t ≤ 33*(max (d.stacks 1).length (d.stacks 2).length+1)+31 at ht
    change e.stacks 1 = binaryNat (CounterPrograms.value (d.stacks 1)+CounterPrograms.value (d.stacks 2)) at h1
    change e.stacks 0 = d.stacks 0 at h0
    have hb : max (d.stacks 1).length (d.stacks 2).length ≤
        max (max (d.stacks 0).length (d.stacks 1).length) (d.stacks 2).length := by omega
    refine ⟨t+1,e,.ite_true h he,by omega,?_,?_,h2,h3⟩
    · simpa [SignedTotals.push,h,hp] using h0
    · simpa [SignedTotals.push,h,hn,hm,binaryNat_value] using h1

def program := compiled command 0 0

/-- Actual trace of a single fixed command, for preloaded data. Output is
the two canonical magnitude buckets, not a final unsigned SAT count. -/
theorem program_execution (d : Data) (hclean : d.stacks 3 = []) :
    ∃ t e, Trace program t (d.withPC (some program.entry)) (e.withPC none) ∧
      t ≤ 33*(max (max (d.stacks 0).length (d.stacks 1).length)
        (d.stacks 2).length+1)+33 ∧
      (totals e).value = (totals d).value +
        (if d.regs 7 then -(CounterPrograms.value (d.stacks 2) : Int)
          else (CounterPrograms.value (d.stacks 2) : Int)) ∧
      e.stacks 2 = [] ∧ e.stacks 3 = [] := by
  obtain ⟨t,e,he,ht,hv,h2,h3⟩ := command_eval d hclean
  refine ⟨t+1,e,compiled_halt_trace he 0 0,by omega,?_,h2,h3⟩
  rw [hv,SignedTotals.push_value]

#print axioms command_padded
#print axioms callBucket_eval
#print axioms binaryNat_value
#print axioms command_eval
#print axioms program_execution
end GeographicAccumulator
end GIR.Complexity
