import GIR.Complexity.Machine.ClusterProducerReset
import GIR.Complexity.Machine.FactorListAdmission

/-! The physical arithmetic boundary between consecutive assignments.
This layer does not depend on the geographic schedule or assignment enumerator. -/
namespace GIR.Complexity.ClusterLifecycle
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open ClusterProductRouting (prodView accView)
open ClusterProducerReset (Data Code core coreRegs coreStacks coreRegs_inj coreStacks_inj)

def ready (W M : Nat) (p : Poly) (d : Data) : Prop :=
  FactorListFold.relation (prodView (core d)) ([],scalar W 1) ∧
  (∃ old, MeasuredPolynomialProduct.ready old
      (SignedAccumulationRuntime.view (accView (core d))) p ∧
    (d.stacks 49).length ≤ FactorListFold.archiveAllowance M) ∧
  d.stacks 51 = [] ∧ d.stacks 108 = [] ∧
  d.stacks 52 = List.replicate W true ∧ d.stacks 53 = [] ∧ d.stacks 54 = [] ∧
  d.regs 65 = false ∧ d.regs 66 = true ∧ d.regs 67 = false ∧ d.regs 71 = false ∧
  d.stacks 109 = FactorListFold.encode (scalar W 1)

def boundary (W M : Nat) (p : Poly) (d : Data) : Prop :=
  ready W M p d ∧ d.stacks 107 = []

/-- Reestablish the complete next-assignment boundary after a measured
product/accumulation call. This lemma is independent of scheduling: the
preceding fixed command must have actually executed and left the stated
physical archives, and their sizes are explicit. -/
theorem finish_eval (first : ClusterProductRouting.Code) (W M : Nat)
    (p q last prod : Poly) (d : Data) (out : ClusterProductRouting.Data)
    (next : PairReplay.Data) (prodEnd : FactorListFold.Data) (t : Nat)
    (ht : Eval first t (core d) out)
    (hnext : MeasuredPolynomialProduct.ready q next (add p q))
    (hview : SignedAccumulationRuntime.view (accView out) =
      RecordPrograms.state PairReplay.outer next false true false [] [])
    (h52 : (accView out).stacks 52 = (accView (core d)).stacks 52)
    (h53 : (accView out).stacks 53 = []) (h54 : (accView out).stacks 54 = [])
    (h55 : out.stacks 55 = []) (h108 : out.stacks 108 = [])
    (hprodEnd : FactorListFold.relation prodEnd (last,prod))
    (hprodFrame : prodView out = ClusterProductRouting.consumed
      (RecordPrograms.state FactorListFold.ports prodEnd false true false [] []))
    (hwidth : d.stacks 52 = List.replicate W true)
    (hunit : d.stacks 109 = FactorListFold.encode (scalar W 1))
    (harch : (FactorListFold.encode last).length ≤ FactorListFold.archiveAllowance M)
    (hscalar : (FactorListFold.encode (scalar W 1)).length ≤ FactorListFold.archiveAllowance M)
    (hqarch : (FactorListFold.encode q).length ≤ FactorListFold.archiveAllowance M) :
    ∃ n e, Eval (.seq (liftCommand first 0 0 coreRegs coreStacks)
        ClusterProducerReset.reset) n d e ∧
      n ≤ t+9*FactorListFold.archiveAllowance M+12 ∧
      boundary W M (add p q) e := by
  let A := FactorListFold.archiveAllowance M
  let a := embedState coreRegs coreStacks d out
  have ha := eval_liftCommand_from_state first 0 0
    coreRegs coreStacks d coreRegs_inj coreStacks_inj ht
  have hav : core a = out :=
    projectState_embed coreRegs coreStacks d out coreRegs_inj coreStacks_inj
  have ha109 : a.stacks 109 = d.stacks 109 := by
    apply embedState_stack_frame
    rintro ⟨i,hi⟩
    have hh : (coreStacks i).val < 109 := i.isLt
    rw [hi] at hh
    omega
  have ha55 : a.stacks 55 = [] :=
    (embedState_stack coreRegs coreStacks d out coreStacks_inj 55).trans h55
  have ha108 : a.stacks 108 = [] :=
    (embedState_stack coreRegs coreStacks d out coreStacks_inj 108).trans h108
  have hprodA : prodView (core a) = ClusterProductRouting.consumed
      (RecordPrograms.state FactorListFold.ports prodEnd false true false [] []) := by
    rw [hav]; exact hprodFrame
  obtain ⟨u,e,hu,hucost,hprod',hsource',haccStacks,hsign',haccRegs,h108',h109'⟩ :=
    ClusterProducerReset.ready_reset W last prod prodEnd a hprodEnd hprodA
      (ha109.trans hunit) ha55 ha108
  have ha104 : a.stacks 104 = FactorListFold.encode last := by
    change (prodView (core a)).stacks 49 = _
    rw [hprodA]
    change Function.update (RecordPrograms.state FactorListFold.ports prodEnd false true false [] []).stacks 0 [] 49 = _
    rw [Function.update_of_ne (by decide : (49 : Fin 53) ≠ 0)]
    exact (RecordPrograms.state_stack_frame FactorListFold.ports prodEnd false true false [] []
      49 (by decide) (by decide)).trans hprodEnd.1.2.2.2.2.2.2.1
  have huBound : u ≤ 9*A+11 := by
    rw [hucost,ha104,ha109,hunit]
    change (FactorListFold.encode last).length ≤ A at harch
    change (FactorListFold.encode (scalar W 1)).length ≤ A at hscalar
    omega
  have hrow : SignedAccumulationRuntime.view (accView (core e)) =
      RecordPrograms.state PairReplay.outer next false true false [] [] := by
    rw [← hview,← hav]
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      change (accView (core e)).regs (SignedAccumulationRuntime.rowRegs i) =
        (accView (core a)).regs (SignedAccumulationRuntime.rowRegs i)
      apply haccRegs
      intro h
      have hh : (SignedAccumulationRuntime.rowRegs i).val < 68 := i.isLt
      rw [h] at hh
      omega
    · funext i
      exact congrFun haccStacks (SignedAccumulationRuntime.rowStacks i)
  have hacc' : MeasuredPolynomialProduct.ready q
      (SignedAccumulationRuntime.view (accView (core e))) (add p q) := by
    rw [hrow]
    exact ProductFactorStep.ready_finished q (add p q) next hnext
  have hlength : (e.stacks 49).length ≤ A := by
    have he49 : e.stacks 49 = FactorListFold.encode q := hacc'.2.2.2.2.2.2.1
    rw [he49]
    exact hqarch
  have h51' : e.stacks 51 = [] :=
    (congrArg (fun b : PairReplay.Data => b.stacks 51) hrow).trans
      (RecordPrograms.state_source PairReplay.outer next false true false [] [])
  have h65' : e.regs 65 = false :=
    (congrArg (fun b : PairReplay.Data => b.regs 65) hrow).trans
      (RecordPrograms.state_tag PairReplay.outer next false true false [] [])
  have h66' : e.regs 66 = true :=
    (congrArg (fun b : PairReplay.Data => b.regs 66) hrow).trans
      (RecordPrograms.state_present PairReplay.outer next false true false [] [])
  have h67' : e.regs 67 = false :=
    (congrArg (fun b : PairReplay.Data => b.regs 67) hrow).trans
      (RecordPrograms.state_found PairReplay.outer next false true false [] [])
  have hwidth' : e.stacks 52 = List.replicate W true := by
    change (accView (core e)).stacks 52 = _
    rw [haccStacks,hav,h52]
    exact hwidth
  have he53 : e.stacks 53 = [] := by
    change (accView (core e)).stacks 53 = []
    rw [haccStacks,hav]
    exact h53
  have he54 : e.stacks 54 = [] := by
    change (accView (core e)).stacks 54 = []
    rw [haccStacks,hav]
    exact h54
  refine ⟨t+1+u,e,ha.seq hu,?_,?_⟩
  · change t+1+u ≤ t+9*A+12
    omega
  · exact ⟨⟨hprod',⟨q,hacc',hlength⟩,h51',h108',hwidth',he53,he54,
      h65',h66',h67',hsign',h109'.trans (ha109.trans hunit)⟩,hsource'⟩

#print axioms finish_eval

end GIR.Complexity.ClusterLifecycle
