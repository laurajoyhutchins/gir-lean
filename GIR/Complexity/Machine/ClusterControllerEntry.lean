import GIR.Complexity.Machine.ClusterAssignmentController
import GIR.Complexity.Machine.ClusterEntry

/-! Lift the physical cluster initializer into the controller's live
workspace without disturbing the source services or traversal ports. -/
namespace GIR.Complexity.ClusterAssignmentController
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT StructuredCalls
open PrefixPolynomialStorage ProducerControl ClusterAssignmentAdmission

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

/-- One fixed cluster command, from a freshly allocated workspace to
the complete ordered cluster sum. Only the actual check and factor
preparation leaf contract remains to be supplied by the producer. -/
def runCluster {R S : Nat} (check prepare : Code R S) : Code R S :=
  .seq (initializeCluster R S) (command check prepare)

theorem runCluster_eval {R S : Nat} (s : Scheme I H) (eta gamma : H)
    (axis color M : Nat) (mask : Mask)
    (check prepare : Code R S) (B : Nat) (P : Data R S → Prop)
    (hP : ServiceFrame P)
    (hStable : ∀ a b, Outside (ports R S) a b → P a → P b)
    (contract : OrderedLeafContract (ports R S) (visit check prepare)
      (Boundary s.width M (emission s eta gamma axis color mask) P) B
      (assignmentWords s axis color))
    (d : Data R S) (down running : Bool)
    (hw : (view d).stacks 52 = List.replicate s.width true)
    (hempty : ∀ i : Fin 110, i ≠ 52 → (view d).stacks i = []) :
    let n := ((List.range s.variables.length).filter
      (fun j => (s.variables[j]!)[axis]! == color)).length
    MaskRep (ports R S) (fun (_ : List Mask) e => P e)
      ⟨n,n,[],down,running,[]⟩ d →
    ∃ t e, Eval (runCluster check prepare) t d e ∧
      t ≤ ClusterEntry.allowance s.width+1+(2*maskNodeCount n n)*(B+11)+3 ∧
      ClusterLifecycle.boundary s.width M
        (schemeClusterSum s eta gamma axis color (s.incidences.zip mask)) (view e) ∧
      P e ∧ e.stacks (ports R S).remaining = List.replicate n true ∧
      e.stacks (ports R S).budget = List.replicate n true ∧
      e.stacks (ports R S).path = [] := by
  dsimp only
  intro hinitial
  let n := ((List.range s.variables.length).filter
    (fun j => (s.variables[j]!)[axis]! == color)).length
  obtain ⟨u,a,hu,hucost,ha⟩ := initialize_eval s.width M n
    (emission s eta gamma axis color mask) P hP d down running hw hempty hinitial
  obtain ⟨v,e,hvCost,hv,hout,hPout,hN,hC,hpath⟩ :=
    command_eval s eta gamma axis color s.width M mask check prepare B P hStable
      contract a down running ha
  refine ⟨u+v,e,hu.seq hv,?_,hout,hPout,hN,hC,hpath⟩
  change v ≤ (2*maskNodeCount n n)*(B+11)+3 at hvCost
  change u+v ≤ ClusterEntry.allowance s.width+1+(2*maskNodeCount n n)*(B+11)+3
  omega

#print axioms runCluster_eval
#print axioms initialize_eval
end GIR.Complexity.ClusterAssignmentController
