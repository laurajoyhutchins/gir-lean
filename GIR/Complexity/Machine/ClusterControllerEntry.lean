import GIR.Complexity.Machine.ClusterAssignmentController
import GIR.Complexity.Machine.ClusterEntry

/-! Lift the physical cluster initializer into the controller's live
workspace without disturbing the source services or traversal ports. -/
namespace GIR.Complexity.ClusterAssignmentController
open GIR.Algebra GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT StructuredCalls
open PrefixPolynomialStorage ProducerControl

def initializeCluster (R S : Nat) : Code R S :=
  liftCommand ClusterEntry.command 0 0 (regs R) (stackMap S)

theorem initialize_eval {R S : Nat} (W M n : Nat) (emit : Mask → Option Poly)
    (P : Data R S → Prop) (hP : ServiceFrame P)
    (d : Data R S) (down running : Bool)
    (hw : (view d).stacks 52 = List.replicate W true)
    (hempty : ∀ i : Fin 110, i ≠ 52 → (view d).stacks i = [])
    (initial : MaskRep (ports R S) (fun (_ : List Mask) e => P e)
      ⟨n,n,[],down,running,[]⟩ d) :
    ∃ t e, Eval (initializeCluster R S) t d e ∧ t ≤ ClusterEntry.allowance W+1 ∧
      MaskRep (ports R S) (Boundary W M emit P) ⟨n,n,[],down,running,[]⟩ e := by
  obtain ⟨t,out,ht,hcost,hboundary⟩ := ClusterEntry.command_eval W M (view d) hw hempty
  let e := embedState (regs R) (stackMap S) d out
  have he := eval_liftCommand_from_state ClusterEntry.command 0 0
    (regs R) (stackMap S) d (regs_inj R) (stackMap_inj S) ht
  have hv : view e = out := projectState_embed (regs R) (stackMap S) d out
    (regs_inj R) (stackMap_inj S)
  have hregs (i : Fin (150+R)) (hi : 145 ≤ i.val) : e.regs i = d.regs i := by
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    have hh := congrArg (fun v : Fin (150+R) => v.val) hj
    change j.val = i.val at hh
    omega
  have hstacks (i : Fin (113+S)) (hi : 110 ≤ i.val) : e.stacks i = d.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have hh := congrArg (fun v : Fin (113+S) => v.val) hj
    change j.val = i.val at hh
    omega
  rcases initial with ⟨hR,hD,hN,hC,hPath,hinit⟩
  refine ⟨t+1,e,he,Nat.add_le_add_right hcost 1,?_,?_,?_,?_,?_,?_⟩
  · exact (hregs _ (by change 145 ≤ 149; decide)).trans hR
  · exact (hregs _ (by change 145 ≤ 148; decide)).trans hD
  · exact (hstacks _ (by change 110 ≤ 110; decide)).trans hN
  · exact (hstacks _ (by change 110 ≤ 111; decide)).trans hC
  · exact (hstacks _ (by change 110 ≤ 112; decide)).trans hPath
  · change ClusterLifecycle.boundary W M [] (view e) ∧ P e
    rw [hv]
    exact ⟨hboundary,hP d e hregs hstacks hinit⟩

#print axioms initialize_eval
end GIR.Complexity.ClusterAssignmentController
