import GIR.Complexity.Machine.DivisionMachine
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-! Compile the whole-word division command using the existing verified
finite instruction-table and primitive-machine compilers. The boundary
is preloaded: the dividend is MSB-first on stack 3 and the positive
divisor is unary on stack 1. The result word is LSB-first on stack 4.
Loading, reversal, and the enclosing binomial arithmetic are separate. -/
namespace GIR.Complexity.DivisionMachine
open OAI.Algorithms.SubexponentialSAT
open StructuredProgram BitProgram
open GIR.Complexity.UnaryCancelMachine (data)

def program := compiled command 3 4

def timeBound (L y : Nat) : Nat := L*(19*y+17)+3

/-- Include the generated halt instruction in the measured execution. -/
theorem division_trace (regs : Fin 4 → Bool) (den : List Unit) (xs : List Bool)
    (hd : 0 < den.length) :
    ∃ (t : Nat) (out : Data), t ≤ timeBound xs.length den.length ∧
      Trace program t ((frame (data regs 0 den.length 0) xs.reverse []).withPC
        (some program.entry)) (out.withPC none) ∧
      decodeCoord (out.stacks 4) = decodeCoord xs / den.length ∧
      out.stacks 0 = List.replicate (decodeCoord xs % den.length) true ∧
      out.stacks 1 = List.replicate den.length true ∧ out.stacks 2 = [] ∧
      out.stacks 3 = [] := by
  obtain ⟨t,out,ht,he,hq,hr,hy,hz,hi⟩ := command_value regs den xs hd
  exact ⟨t+1,out,by unfold timeBound; omega,
    compiled_halt_trace he 3 4,hq,hr,hy,hz,hi⟩

/-- The same fixed instruction table has a primitive tape-machine trace.
The overhead is a single program-dependent constant, independent of
both operands. This is a preloaded configuration-to-configuration result. -/
theorem division_primitive (regs : Fin 4 → Bool) (den : List Unit) (xs : List Bool)
    (hd : 0 < den.length) :
    ∃ (out : Data), Computation.RunsIn (primitive program).step
      (primitiveOverhead program * timeBound xs.length den.length)
      (primitiveCfg program ((frame (data regs 0 den.length 0) xs.reverse []).withPC
        (some program.entry))) (primitiveCfg program (out.withPC none)) ∧
      decodeCoord (out.stacks 4) = decodeCoord xs / den.length ∧
      out.stacks 0 = List.replicate (decodeCoord xs % den.length) true ∧
      out.stacks 1 = List.replicate den.length true ∧ out.stacks 2 = [] ∧
      out.stacks 3 = [] := by
  obtain ⟨t,out,ht,he,hq,hr,hy,hz,hi⟩ := division_trace regs den xs hd
  exact ⟨out,(primitive_trace program he).mono (Nat.mul_le_mul_left _ ht),
    hq,hr,hy,hz,hi⟩

/-- A deliberately conservative prefix-space envelope. Each actual
bit-program transition allocates at most one stack cell. This proves a
bound on all reachable prefixes, not just the final stack lengths. -/
theorem division_prefix_space (regs : Fin 4 → Bool) (den : List Unit) (xs : List Bool)
    (j : Nat) (c : Cfg 4 5 (size command+1))
    (hj : j ≤ timeBound xs.length den.length)
    (h : Trace program j ((frame (data regs 0 den.length 0) xs.reverse []).withPC
      (some program.entry)) c) :
    dataBits c ≤ stackBits (frame (data regs 0 den.length 0) xs.reverse []).stacks +
      timeBound xs.length den.length := by
  have hs := trace_dataBits program h
  change dataBits c ≤ stackBits (frame (data regs 0 den.length 0) xs.reverse []).stacks+j at hs
  omega

/-- The preloaded state contains exactly the dividend and the unary
divisor. Empty accumulator, scratch, and quotient stacks cost no cells. -/
theorem division_initial_bits (regs : Fin 4 → Bool) (den : List Unit) (xs : List Bool) :
    stackBits (frame (data regs 0 den.length 0) xs.reverse []).stacks =
      den.length+xs.length := by
  simp [stackBits,Fin.sum_univ_succ,frame,data]

theorem division_prefix_bound (regs : Fin 4 → Bool) (den : List Unit) (xs : List Bool)
    (j : Nat) (c : Cfg 4 5 (size command+1))
    (hj : j ≤ timeBound xs.length den.length)
    (h : Trace program j ((frame (data regs 0 den.length 0) xs.reverse []).withPC
      (some program.entry)) c) :
    dataBits c ≤ den.length+xs.length+timeBound xs.length den.length := by
  have hs := division_prefix_space regs den xs j c hj h
  rwa [division_initial_bits] at hs

/-- Specialize the actual compiled trace to a consecutive binomial
coefficient update. Its encoded product is preloaded, and the proven
exact division leaves the remainder empty. -/
theorem binomial_trace (regs : Fin 4 → Bool) (n j : Nat) (hj : j < n) :
    let xs := encodeCoord (2*n+1) ((GIR.RobustRetrieval.statsRun n j).1*(n-j))
    let den := List.replicate (j+1) ()
    ∃ (t : Nat) (out : Data), t ≤ (2*n+1)*(19*n+17)+3 ∧
      Trace program t ((frame (data regs 0 den.length 0) xs.reverse []).withPC
        (some program.entry)) (out.withPC none) ∧
      decodeCoord (out.stacks 4) = (GIR.RobustRetrieval.statsRun n (j+1)).1 ∧
      out.stacks 0 = [] ∧ out.stacks 1 = List.replicate den.length true ∧
      out.stacks 2 = [] ∧ out.stacks 3 = [] := by
  dsimp only
  let xs := encodeCoord (2*n+1) ((GIR.RobustRetrieval.statsRun n j).1*(n-j))
  let den := List.replicate (j+1) ()
  have hd : 0 < den.length := by simp [den]
  have hv := (SmallDivisor.encoded_binomial_division n j hj)
  obtain ⟨t,rs,ht,he⟩ := command_eval regs den xs hd
  have hq : decodeCoord (SmallDivisor.divideWord den xs).1 =
      (GIR.RobustRetrieval.statsRun n (j+1)).1 := hv.1
  have hr : (SmallDivisor.divideWord den xs).2 = [] := hv.2.1
  have hw : xs.length = 2*n+1 := encodeCoord_length _ _
  have hden : den.length ≤ n := by simp [den]; omega
  have hb : xs.length*(19*den.length+17) ≤ (2*n+1)*(19*n+17) := by
    rw [hw]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨t+1,_,by omega,compiled_halt_trace he 3 4,hq,?_,rfl,rfl,rfl⟩
  change List.replicate (SmallDivisor.divideWord den xs).2.length true = []
  rw [hr]
  rfl

#print axioms division_trace
#print axioms division_primitive
#print axioms division_prefix_space
#print axioms division_initial_bits
#print axioms division_prefix_bound
#print axioms binomial_trace
end GIR.Complexity.DivisionMachine
