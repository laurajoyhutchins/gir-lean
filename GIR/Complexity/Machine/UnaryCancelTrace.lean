import GIR.Complexity.Machine.UnaryCancelMachine

/-! Discharge the finite instruction-table compilation boundary using
the existing verified structured compiler. The caller supplies unary
stack operands; loading and full division are separate obligations. -/
namespace GIR.Complexity.UnaryCancelMachine
open OAI.Algorithms.SubexponentialSAT.StructuredProgram
open OAI.Algorithms.SubexponentialSAT.BitProgram

def program := compiled cancelCommand 0 0

theorem cancel_trace (regs : Fin 4 → Bool) (xs ys : List Unit) :
    ∃ (t : Nat) (out : Data), t ≤ 12*ys.length+8 ∧
      Trace program t
        ((data regs xs.length ys.length 0).withPC (some program.entry))
        (out.withPC none) ∧
      out.stacks 1 = List.replicate ys.length true ∧ out.stacks 2 = [] ∧
      (match SmallDivisor.cancel xs ys with
      | none => out.regs 3 = false ∧ out.stacks 0 = List.replicate xs.length true
      | some zs => out.regs 3 = true ∧ out.stacks 0 = List.replicate zs.length true) := by
  obtain ⟨t,out,ht,he,hy,hz,hv⟩ := cancelCommand_refines regs xs ys
  exact ⟨t+1,out,by omega,compiled_halt_trace he 0 0,hy,hz,hv⟩

#print axioms cancel_trace
end GIR.Complexity.UnaryCancelMachine
