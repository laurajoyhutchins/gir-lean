import GIR.Complexity.Representation.BatchRecordModel
import OAI.Algorithms.SubexponentialSAT.ExecCNFMembership

/-! Reuse the recovered linear-time comparison callback on the exact
canonical coordinate payload already used by TermWords. No new fixed-width
key format or quadratic singleton membership input is required. The key
payloads have already been generated and normalized; that cost belongs
to the caller. -/
namespace GIR.Complexity.InsertionKeyMachine
open GIR.Counting
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open StructuredCalls
open ExecCNFMembership

def keyPayload (e : Exponent) : List Bool :=
  ProgramEncoding.encodeRecords (e.map binaryNat)

theorem termWords_key (e : Exponent) (c : Int) :
    ProgramEncoding.encodeRecords (termWords binaryNat (e,c)).coordinates =
      keyPayload e := rfl

private theorem decode_key (e : Exponent) :
    (e.map binaryNat).map BinaryArithmetic.toNat = e := by
  induction e with
  | nil => rfl
  | cons x xs ih => simp [BatchRecordModel.binaryNat_toNat,ih]

theorem keyPayload_injective (e f : Exponent) :
    keyPayload e = keyPayload f ↔ e = f := by
  constructor
  · intro h
    have hr := congrArg ProgramEncoding.readRecords h
    simp only [keyPayload,ProgramEncoding.readRecords_encodeRecords] at hr
    have hp := congrArg Prod.fst (Option.some.inj hr)
    have hv := congrArg (List.map BinaryArithmetic.toNat) hp
    simpa only [decode_key] using hv
  · intro h
    rw [h]

theorem keyPayload_reverse_eq (e f : Exponent) :
    (keyPayload e).reverse = (keyPayload f).reverse ↔ e = f := by
  constructor
  · intro h
    apply (keyPayload_injective e f).mp
    simpa only [List.reverse_reverse] using congrArg List.reverse h
  · intro h
    rw [h]

/-- Preserve the query and remaining input, consume the compared key,
clear the copy and temporary stacks even on an early mismatch, and leave
the actual equality result on register 4. Reuse the fixed callback code. -/
theorem compareKey_eval (e f : Exponent) (d : Data)
    (hcurrent : d.stacks 1 = (keyPayload f).reverse)
    (hquery : d.stacks 2 = (keyPayload e).reverse)
    (hcopy : d.stacks 3 = []) (htmp : d.stacks 4 = []) :
    ∃ n ≤ 20*((keyPayload f).length+(keyPayload e).length+1),
      ∃ out : Data, Eval callback n d out ∧
        out.regs 4 = decide (e = f) ∧
        out.stacks 0 = d.stacks 0 ∧ out.stacks 1 = [] ∧
        out.stacks 2 = d.stacks 2 ∧ out.stacks 3 = [] ∧ out.stacks 4 = [] ∧
        out.regs 5 = d.regs 5 ∧ out.regs 6 = d.regs 6 := by
  obtain ⟨n,hn,out,ht,ha,h0,h1,h2,h3,h4,h5,h6⟩ :=
    callback_eval d hcopy htmp
  rw [hcurrent,hquery,List.length_reverse,List.length_reverse] at hn
  rw [hcurrent,hquery] at ha
  have hanswer : out.regs 4 = decide (e = f) := by
    by_cases h : e = f
    · have hk := (keyPayload_reverse_eq f e).mpr h.symm
      simpa [hk,h] using ha
    · have hk : (keyPayload f).reverse ≠ (keyPayload e).reverse :=
        fun hh => h ((keyPayload_reverse_eq f e).mp hh).symm
      simpa [hk,h] using ha
  exact ⟨n,hn,out,ht,hanswer,h0,h1,h2,h3,h4,h5,h6⟩

theorem keyPayload_length (e : Exponent) (H : Nat)
    (h : ∀ x ∈ e, (binaryNat x).length ≤ H) :
    (keyPayload e).length ≤ 1+(2*H+2)*e.length := by
  unfold keyPayload
  have hh := ProgramEncoding.encodeRecords_length_le (e.map binaryNat) H (by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact h x hx)
  simpa only [List.length_map] using hh

/-- Uniform per-comparison allowance including query copy and cleanup. -/
theorem compareKey_uniform (e f : Exponent) (d : Data) (W H : Nat)
    (he : e.length ≤ W) (hf : f.length ≤ W)
    (hwe : ∀ x ∈ e, (binaryNat x).length ≤ H)
    (hwf : ∀ x ∈ f, (binaryNat x).length ≤ H)
    (hcurrent : d.stacks 1 = (keyPayload f).reverse)
    (hquery : d.stacks 2 = (keyPayload e).reverse)
    (hcopy : d.stacks 3 = []) (htmp : d.stacks 4 = []) :
    ∃ n ≤ 20*(2*(1+(2*H+2)*W)+1),
      ∃ out : Data, Eval callback n d out ∧
        out.regs 4 = decide (e = f) ∧
        out.stacks 0 = d.stacks 0 ∧ out.stacks 1 = [] ∧
        out.stacks 2 = d.stacks 2 ∧ out.stacks 3 = [] ∧ out.stacks 4 = [] ∧
        out.regs 5 = d.regs 5 ∧ out.regs 6 = d.regs 6 := by
  obtain ⟨n,hn,out,h⟩ := compareKey_eval e f d hcurrent hquery hcopy htmp
  have he' := (keyPayload_length e H hwe).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left (2*H+2) he) 1)
  have hf' := (keyPayload_length f H hwf).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left (2*H+2) hf) 1)
  refine ⟨n,hn.trans (Nat.mul_le_mul_left 20 ?_),out,h⟩
  omega

#print axioms compareKey_uniform
#print axioms termWords_key
#print axioms keyPayload_injective
#print axioms keyPayload_reverse_eq
#print axioms compareKey_eval
#print axioms keyPayload_length
end GIR.Complexity.InsertionKeyMachine
