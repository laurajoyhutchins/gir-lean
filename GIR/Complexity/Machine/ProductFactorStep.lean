import GIR.Complexity.Machine.CoarseCompleteProduct
import GIR.Complexity.Machine.ProductHandoff

/-! A measured consecutive factor step. This is the actual handoff
followed by the actual complete multiplication, with the previous
accumulator moved by the machine. The next serialized factor must be
provided by its producer or a physical record reader. -/
namespace GIR.Complexity.ProductFactorStep
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open PairReplay (Data Code)
open MeasuredPolynomialFold (encodeTerm)
open CoarseSimulation

def command : Code := .seq ProductHandoff.command MeasuredPolynomialProduct.command

theorem records_eq (p : Poly) :
    InsertionRecordIterator.records p = p.map encodeTerm := by
  simp [InsertionRecordIterator.records,encodeTerm,List.map_map,Function.comp_def]

/-- The final iterator controls and consumed left cursor do not change
the actual accumulator or right-archive invariant. -/
theorem ready_finished (q a : Poly) (d : Data)
    (hd : MeasuredPolynomialProduct.ready q d a) :
    MeasuredPolynomialProduct.ready q
      (RecordPrograms.state PairReplay.outer d false true false [] []) a := by
  let e := RecordPrograms.state PairReplay.outer d false true false [] []
  rcases hd with ⟨hp,h35,h24,h46,h47,h48,h49,h50⟩
  have hf (i : Fin 52) (h : i ≠ 51) : e.stacks i = d.stacks i := by
    by_cases h' : i = 46
    · subst i
      exact (RecordPrograms.state_payload PairReplay.outer d false true false [] []).trans h46.symm
    · exact RecordPrograms.state_stack_frame PairReplay.outer d false true false [] [] i h h'
  have hv : (PairReplay.view e).stacks = (PairReplay.view d).stacks := by
    funext i
    change e.stacks (PairReplay.stackMap i) = d.stacks (PairReplay.stackMap i)
    apply hf
    intro h
    have hv : (PairReplay.stackMap i).val < 46 := i.isLt
    rw [h] at hv
    omega
  have hr : MeasuredPairInsertion.ready a (PairReplay.view e) := by
    unfold MeasuredPairInsertion.ready at hp ⊢
    rw [hv]
    exact hp
  exact ⟨hr,(hf 35 (by decide)).trans h35,(hf 24 (by decide)).trans h24,
    (hf 46 (by decide)).trans h46,(hf 47 (by decide)).trans h47,
    (hf 48 (by decide)).trans h48,(hf 49 (by decide)).trans h49,
    (hf 50 (by decide)).trans h50⟩

/-- All local costs in a consecutive product are now real measured
instructions, including disposal of the previous operand archive.
The three physical input lengths are bounded separately by callers. -/
theorem command_eval (W D E B M : Nat) (old p q : Poly) (d : Data)
    (hd : MeasuredPolynomialProduct.ready old d p) (h51 : d.stacks 51 = [])
    (hp : KeysWithin (BoundedKey W D) p) (hnp : (keys p).Nodup)
    (hq : KeysWithin (BoundedKey W E) q) (hnq : (keys q).Nodup)
    (hmp : coefficientMass p ≤ 2^B) (hmq : coefficientMass q ≤ 2^B)
    (hm : coefficientMass p*coefficientMass q ≤ 2^B)
    (hw : W ≤ M) (hh : upperExponent (D+E) ≤ M) (hb : B ≤ M)
    (hs : (D+E+1)^W ≤ M) :
    ∃ t e, Eval command t (ProductHandoff.staged d q) e ∧
      t ≤ 2*(encodeRecords (old.map encodeTerm)).length+
        3*(encodeRecords (q.map encodeTerm)).length+
        6*(encodeRecords (p.map encodeTerm)).length+14+
        productResourceAllowance M ∧
      MeasuredPolynomialProduct.ready q e (mul p q) ∧ e.stacks 51 = [] ∧
      e.stacks 0 = encodeRecords ((mul p q).map encodeTerm) := by
  obtain ⟨j,a,hj,hcost,ha,ha51⟩ := ProductHandoff.ready_next old p q d hd h51
  rw [records_eq] at ha51 hcost
  obtain ⟨k,next,hk,hready,hout⟩ :=
    complete_product_block W D E B M p q a ha hp hnp hq hnq hmp hmq hm
      hw hh hb hs (a.regs 65) (a.regs 66) (a.regs 67)
  have hself : RecordPrograms.state PairReplay.outer a (a.regs 65) (a.regs 66)
      (a.regs 67) (encodeRecords (p.map encodeTerm)) [] = a :=
    RecordPrograms.state_eq_self PairReplay.outer a (a.regs 65) (a.regs 66)
      (a.regs 67) _ [] rfl rfl rfl ha51 ha.2.2.2.1
  let e := RecordPrograms.state PairReplay.outer next false true false [] []
  have he := hk.eval
  change Eval MeasuredPolynomialProduct.command k
    (RecordPrograms.state PairReplay.outer a (a.regs 65) (a.regs 66)
      (a.regs 67) (encodeRecords (p.map encodeTerm)) []) e at he
  rw [hself] at he
  rw [records_eq] at hout
  have hpos : 1 ≤ productResourceAllowance M := by
    have h : 0 < productResourceAllowance M := by
      unfold productResourceAllowance
      positivity
    omega
  have hktime : k ≤ productResourceAllowance M := by
    simpa only [Nat.one_mul] using hk.time_le hpos
  exact ⟨j+k,e,hj.seq he,Nat.add_le_add hcost hktime,
    ready_finished q (mul p q) next hready,
    RecordPrograms.state_source PairReplay.outer next false true false [] [],hout⟩

#print axioms records_eq
#print axioms ready_finished
#print axioms command_eval
end GIR.Complexity.ProductFactorStep
