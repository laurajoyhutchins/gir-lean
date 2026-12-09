import GIR.Complexity.Machine.ClusterLifecycle
import GIR.Complexity.Machine.OrderedAssignmentExecution

/-! The actual assignment controller, with an admitted branch consisting
of physical factor preparation, the fixed multiplication/accumulation
machine and charged reset. A rejected assignment executes only the
physical check and the branch guard. The check and preparation services
are fixed Cmd values, with actual Eval contracts supplied by the
geographic producer. They are not atomic semantic callbacks. -/
namespace GIR.Complexity.ClusterAssignmentController
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open PreparedBatchProduction Mathematical.ProducerResources
open PrefixPolynomialStorage ClusterAssignmentAdmission ProducerControl

abbrev Data (R S : Nat) := StructuredProgram.State (150+R) (113+S)
abbrev Code (R S : Nat) := Cmd (150+R) (113+S)

def regs (R : Nat) (i : Fin 145) : Fin (150+R) := ⟨i.val,by omega⟩
def stackMap (S : Nat) (i : Fin 110) : Fin (113+S) := ⟨i.val,by omega⟩
theorem regs_inj (R : Nat) : Function.Injective (regs R) :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin (150+R) => j.val) h)
theorem stackMap_inj (S : Nat) : Function.Injective (stackMap S) :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin (113+S) => j.val) h)
def view {R S : Nat} (d : Data R S) : ClusterProducerReset.Data :=
  projectState (regs R) (stackMap S) d

def flag (R : Nat) : Fin (150+R) := ⟨145,by omega⟩
def ports (R S : Nat) : Ports (150+R) (113+S) :=
  ⟨⟨146,by omega⟩,⟨147,by omega⟩,⟨148,by omega⟩,⟨149,by omega⟩,
    ⟨110,by omega⟩,⟨111,by omega⟩,⟨112,by omega⟩⟩
theorem ports_valid (R S : Nat) : Valid (ports R S) := by
  constructor <;> intro h <;> have hh := congrArg Fin.val h <;> simp [ports] at hh

def accepted (R S : Nat) : Code R S :=
  liftCommand ClusterLifecycle.accepted 0 0 (regs R) (stackMap S)
def visitWith {R S : Nat} (check prepare : Code R S)
    (coreCommand : ClusterProducerReset.Code) : Code R S :=
  .seq check (.ite (flag R)
    (.seq prepare (liftCommand coreCommand 0 0 (regs R) (stackMap S))) (.base .skip))

def visit {R S : Nat} (check prepare : Code R S) : Code R S :=
  visitWith check prepare ClusterLifecycle.accepted
def command {R S : Nat} (check prepare : Code R S) : Code R S :=
  assignments (ports R S) (visit check prepare)

def Boundary {R S : Nat} (W M : Nat) (emit : Mask → Option Poly)
    (P : Data R S → Prop) (seen : List Mask) (d : Data R S) : Prop :=
  ClusterLifecycle.boundary W M (sumPrefix emit seen seen.length) (view d) ∧ P d

def Prepared {R S : Nat} (W M : Nat) (emit : Mask → Option Poly)
    (P : Data R S → Prop) (seen : List Mask) (d : Data R S) : Prop :=
  ClusterLifecycle.ready W M (sumPrefix emit seen seen.length) (view d) ∧ P d

/-- Additional source archives live outside the arithmetic workspace.
This frame assumption states exactly which physical data the services
need to retain, independently of the cluster sum or proof-side history. -/
def ServiceFrame {R S : Nat} (P : Data R S → Prop) : Prop :=
  ∀ a b, (∀ i : Fin (150+R), 145 ≤ i.val → b.regs i = a.regs i) →
    (∀ i : Fin (113+S), 110 ≤ i.val → b.stacks i = a.stacks i) →
    P a → P b

theorem boundary_stable {R S : Nat} (W M : Nat) (emit : Mask → Option Poly)
    (P : Data R S → Prop)
    (hP : ∀ a b, Outside (ports R S) a b → P a → P b) :
    Stable (ports R S) (Boundary W M emit P) := by
  intro z a b h ha
  have hv : view b = view a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      change b.regs (regs R i) = a.regs (regs R i)
      apply h.1 <;> intro hh
      all_goals
        have hval := congrArg (fun j : Fin (150+R) => j.val) hh
        simp [regs,ports] at hval
        omega
    · funext i
      change b.stacks (stackMap S i) = a.stacks (stackMap S i)
      apply h.2 <;> intro hh
      all_goals
        have hval := congrArg (fun j : Fin (113+S) => j.val) hh
        simp [stackMap,ports] at hval
        omega
  exact ⟨by rw [hv]; exact ha.1,hP a b h ha.2⟩

/-- Compose actual check, preparation and arithmetic traces at the next
ordered leaf. The predicate Q describes the live prepared source and is
consumed by the accepted execution; it is not an execution oracle. -/
theorem leaf_contract_from_execution {R S : Nat} (W M : Nat)
    (emit : Mask → Option Poly) (admitted : Mask → Bool) (ws : List Mask)
    (check prepare : Code R S) (coreCommand : ClusterProducerReset.Code)
    (C F L : Nat) (P : Data R S → Prop) (Q : Mask → Data R S → Prop)
    (hP : ServiceFrame P)
    (hReject : ∀ bits, admitted bits = false → emit bits = none) :
    let A := Boundary W M emit P
    let Ap := Prepared W M emit P
    (∀ seen path rest cap d, ws = seen++path.reverse::rest →
      MaskRep (ports R S) A ⟨0,cap,path,true,true,seen⟩ d →
      ∃ n e, n ≤ C ∧ Eval check n d e ∧
        MaskRep (ports R S) A ⟨0,cap,path,true,true,seen⟩ e ∧
        e.regs (flag R) = admitted path.reverse) →
    (∀ seen path rest cap d, ws = seen++path.reverse::rest →
      admitted path.reverse = true →
      MaskRep (ports R S) A ⟨0,cap,path,true,true,seen⟩ d →
      ∃ n e, n ≤ F ∧ Eval prepare n d e ∧
        MaskRep (ports R S) Ap ⟨0,cap,path,true,true,seen⟩ e ∧ Q path.reverse e) →
    (∀ seen bits rest (d : Data R S), ws = seen++bits::rest →
      admitted bits = true → Prepared W M emit P seen d → Q bits d →
      ∃ t out, Eval coreCommand t (view d) out ∧ t ≤ L ∧
        ClusterLifecycle.boundary W M
          (sumPrefix emit (seen++[bits]) (seen++[bits]).length) out) →
    OrderedLeafContract (ports R S) (visitWith check prepare coreCommand) A
      (C+F+L+2) ws := by
  dsimp only
  let A := Boundary W M emit P
  let Ap := Prepared W M emit P
  intro hcheck hprepare hexecute seen path rest cap d hsplit hd
  obtain ⟨c,a,hc,hea,ha,hflag⟩ := hcheck seen path rest cap d hsplit hd
  by_cases hg : admitted path.reverse = true
  · obtain ⟨p,b,hp,heb,hb,hsource⟩ := hprepare seen path rest cap a hsplit hg ha
    obtain ⟨t,out,ht,htcost,hout⟩ := hexecute seen path.reverse rest b
      hsplit hg hb.2.2.2.2.2 hsource
    let e := embedState (regs R) (stackMap S) b out
    have he' := eval_liftCommand_from_state coreCommand 0 0
      (regs R) (stackMap S) b (regs_inj R) (stackMap_inj S) ht
    have hview : view e = out :=
      projectState_embed (regs R) (stackMap S) b out (regs_inj R) (stackMap_inj S)
    have hregs (i : Fin (150+R)) (hi : 145 ≤ i.val) : e.regs i = b.regs i := by
      apply embedState_register_frame
      rintro ⟨j,hj⟩
      have hh := congrArg (fun v : Fin (150+R) => v.val) hj
      change j.val = i.val at hh
      omega
    have hstacks (i : Fin (113+S)) (hi : 110 ≤ i.val) : e.stacks i = b.stacks i := by
      apply embedState_stack_frame
      rintro ⟨j,hj⟩
      have hh := congrArg (fun v : Fin (113+S) => v.val) hj
      change j.val = i.val at hh
      omega
    have hA : A (appendAssignment path.reverse seen) e := by
      change ClusterLifecycle.boundary W M
        (sumPrefix emit (seen++[path.reverse]) (seen++[path.reverse]).length) (view e) ∧ P e
      rw [hview]
      exact ⟨hout,hP b e hregs hstacks hb.2.2.2.2.2.2⟩
    have hflag' : a.regs (flag R) = true := hflag.trans hg
    have hbranch : Eval (.ite (flag R)
        (.seq prepare (liftCommand coreCommand 0 0 (regs R) (stackMap S))) (.base .skip))
        (p+(t+1)+1) a e := .ite_true hflag' (heb.seq he')
    refine ⟨c+(p+(t+1)+1),e,by omega,hea.seq hbranch,?_⟩
    rcases hb with ⟨hR,hD,hN,hC,hPath,_⟩
    exact ⟨(hregs _ (by change 145 ≤ 149; decide)).trans hR,
      (hregs _ (by change 145 ≤ 148; decide)).trans hD,
      (hstacks _ (by change 110 ≤ 110; decide)).trans hN,
      (hstacks _ (by change 110 ≤ 111; decide)).trans hC,
      (hstacks _ (by change 110 ≤ 112; decide)).trans hPath,hA⟩
  · have hfalse : admitted path.reverse = false := by
      cases h : admitted path.reverse
      · rfl
      · exact False.elim (hg h)
    have hemit : emit path.reverse = none := hReject _ hfalse
    have hbranch : Eval (.ite (flag R)
        (.seq prepare (liftCommand coreCommand 0 0 (regs R) (stackMap S))) (.base .skip)) 1 a a :=
      .ite_false (hflag.trans hfalse) (.base (.skip _))
    rcases ha with ⟨hR,hD,hN,hC,hPath,hA⟩
    have hA' : A (appendAssignment path.reverse seen) a := by
      change ClusterLifecycle.boundary W M
        (sumPrefix emit (seen++[path.reverse]) (seen++[path.reverse]).length) (view a) ∧ P a
      rw [ClusterLifecycle.next_prefix,hemit]
      exact hA
    exact ⟨c+1,a,by omega,hea.seq hbranch,⟨hR,hD,hN,hC,hPath,hA'⟩⟩

#print axioms leaf_contract_from_execution

/-- One concrete controller leaf. The two service obligations require
actual physical execution and exact checked/serialized output on the
same live state and actual assignment path. They preserve all enclosing
controller ports and the arithmetic boundary. -/
theorem leaf_contract {R S : Nat} (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis color : Nat) (mask : Mask)
    (check prepare : Code R S) (C F : Nat) (P : Data R S → Prop)
    (hP : ServiceFrame P) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let emit := emission s (s.unpack eta) (s.unpack gamma) axis color mask
    let M := producerDimension r N f
    let A := Boundary s.width M emit P
    let Ap := Prepared s.width M emit P
    (∀ seen path rest cap d, assignmentWords s axis color = seen++path.reverse::rest →
      MaskRep (ports R S) A ⟨0,cap,path,true,true,seen⟩ d →
      ∃ n e, n ≤ C ∧ Eval check n d e ∧
        MaskRep (ports R S) A ⟨0,cap,path,true,true,seen⟩ e ∧
        e.regs (flag R) = s.localChecks (s.unpack eta) (s.unpack gamma) axis color
          (clusterAssignment s axis color path.reverse)) →
    (∀ seen path rest cap d, assignmentWords s axis color = seen++path.reverse::rest →
      s.localChecks (s.unpack eta) (s.unpack gamma) axis color
        (clusterAssignment s axis color path.reverse) = true →
      MaskRep (ports R S) A ⟨0,cap,path,true,true,seen⟩ d →
      ∃ n e, n ≤ F ∧ Eval prepare n d e ∧
        MaskRep (ports R S) Ap ⟨0,cap,path,true,true,seen⟩ e ∧
        (view e).stacks 107 = encodeRecords
          ((clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask)
            (clusterAssignment s axis color path.reverse)).map FactorListFold.encode)) →
    OrderedLeafContract (ports R S) (visit check prepare) A
      (C+F+ClusterLifecycle.allowance M+2) (assignmentWords s axis color) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  let emit := emission s (s.unpack eta) (s.unpack gamma) axis color mask
  let M := producerDimension r N f
  let admitted := fun bits => s.localChecks (s.unpack eta) (s.unpack gamma)
    axis color (clusterAssignment s axis color bits)
  let Q := fun (bits : Mask) (d : Data R S) => (view d).stacks 107 = encodeRecords
    ((clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask)
      (clusterAssignment s axis color bits)).map FactorListFold.encode)
  intro hcheck hprepare
  have hReject (bits : Mask) (h : admitted bits = false) : emit bits = none := by
    change (if admitted bits then some (product s.width
      (clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask)
        (clusterAssignment s axis color bits))) else none) = none
    rw [h]
    rfl
  apply leaf_contract_from_execution s.width M emit admitted (assignmentWords s axis color)
    check prepare ClusterLifecycle.accepted C F (ClusterLifecycle.allowance M) P Q hP
      hReject hcheck hprepare
  intro seen bits rest d hsplit haccepted hready hsource
  exact ClusterLifecycle.accepted_eval r N f hr hv eta gamma he axis color mask
    seen bits rest (view d) hsplit haccepted hready.1 hsource

/-- Complete assignment-controller execution with an exact final
cluster polynomial, including all repeated reseeding and rejected
assignment branches. The remaining caller obligations are the measured
physical check and factor producer service contracts above. -/
theorem command_eval {R S : Nat} (s : Scheme I H) (eta gamma : H)
    (axis color W M : Nat) (mask : Mask)
    (check prepare : Code R S) (B : Nat) (P : Data R S → Prop)
    (hP : ∀ a b, Outside (ports R S) a b → P a → P b)
    (contract : OrderedLeafContract (ports R S) (visit check prepare)
      (Boundary W M (emission s eta gamma axis color mask) P) B
      (assignmentWords s axis color))
    (d : Data R S) (down running : Bool)
    (initial : MaskRep (ports R S) (Boundary W M (emission s eta gamma axis color mask) P)
      ⟨((List.range s.variables.length).filter (fun j => (s.variables[j]!)[axis]! == color)).length,
       ((List.range s.variables.length).filter (fun j => (s.variables[j]!)[axis]! == color)).length,
       [],down,running,[]⟩ d) :
    let n := ((List.range s.variables.length).filter (fun j => (s.variables[j]!)[axis]! == color)).length
    ∃ t e, t ≤ (2*maskNodeCount n n)*(B+11)+3 ∧
      Eval (command check prepare) t d e ∧
      ClusterLifecycle.boundary W M (schemeClusterSum s eta gamma axis color
        (s.incidences.zip mask)) (view e) ∧ P e ∧
      e.stacks (ports R S).remaining = List.replicate n true ∧
      e.stacks (ports R S).budget = List.replicate n true ∧
      e.stacks (ports R S).path = [] := by
  dsimp only
  let n := ((List.range s.variables.length).filter (fun j => (s.variables[j]!)[axis]! == color)).length
  obtain ⟨t,e,ht,he,hR,hD,hN,hC,hPath,hA⟩ := ordered_assignments_eval
    (ports R S) (ports_valid R S) (visit check prepare)
    (Boundary W M (emission s eta gamma axis color mask) P)
    (boundary_stable W M _ P hP) B n contract d down running initial
  change Boundary W M (emission s eta gamma axis color mask) P
    (assignmentWords s axis color) e at hA
  unfold Boundary at hA
  rw [full_sum] at hA
  exact ⟨t,e,ht,he,hA.1,hA.2,hN,hC,hPath⟩

/-- Scheduled specialization: all arithmetic, resets, controller
iteration and final cluster equality are derived here from the actual
scheduled construction. The two producer service traces are the only
local service hypotheses, together with the prepared input invariant. -/
theorem scheduled_eval {R S : Nat} (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis color : Nat) (mask : Mask)
    (check prepare : Code R S) (C F : Nat) (P : Data R S → Prop)
    (hP : ServiceFrame P)
    (hStable : ∀ a b, Outside (ports R S) a b → P a → P b)
    (d : Data R S) (down running : Bool) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let emit := emission s (s.unpack eta) (s.unpack gamma) axis color mask
    let M := producerDimension r N f
    let A := Boundary s.width M emit P
    let Ap := Prepared s.width M emit P
    let n := ((List.range s.variables.length).filter (fun j => (s.variables[j]!)[axis]! == color)).length
    (∀ seen path rest cap d, assignmentWords s axis color = seen++path.reverse::rest →
      MaskRep (ports R S) A ⟨0,cap,path,true,true,seen⟩ d →
      ∃ t e, t ≤ C ∧ Eval check t d e ∧
        MaskRep (ports R S) A ⟨0,cap,path,true,true,seen⟩ e ∧
        e.regs (flag R) = s.localChecks (s.unpack eta) (s.unpack gamma) axis color
          (clusterAssignment s axis color path.reverse)) →
    (∀ seen path rest cap d, assignmentWords s axis color = seen++path.reverse::rest →
      s.localChecks (s.unpack eta) (s.unpack gamma) axis color
        (clusterAssignment s axis color path.reverse) = true →
      MaskRep (ports R S) A ⟨0,cap,path,true,true,seen⟩ d →
      ∃ t e, t ≤ F ∧ Eval prepare t d e ∧
        MaskRep (ports R S) Ap ⟨0,cap,path,true,true,seen⟩ e ∧
        (view e).stacks 107 = encodeRecords
          ((clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask)
            (clusterAssignment s axis color path.reverse)).map FactorListFold.encode)) →
    MaskRep (ports R S) A ⟨n,n,[],down,running,[]⟩ d →
    ∃ t e, t ≤ (2*maskNodeCount n n)*(C+F+ClusterLifecycle.allowance M+13)+3 ∧
      Eval (command check prepare) t d e ∧
      ClusterLifecycle.boundary s.width M
        (schemeClusterSum s (s.unpack eta) (s.unpack gamma) axis color
          (s.incidences.zip mask)) (view e) ∧ P e ∧
      e.stacks (ports R S).remaining = List.replicate n true ∧
      e.stacks (ports R S).budget = List.replicate n true ∧
      e.stacks (ports R S).path = [] := by
  dsimp only
  intro hcheck hprepare hinitial
  let s := preparedView (scheduledPrepared 1 r r N f)
  let M := producerDimension r N f
  let B := C+F+ClusterLifecycle.allowance M+2
  let n := ((List.range s.variables.length).filter (fun j => (s.variables[j]!)[axis]! == color)).length
  have hleaf := leaf_contract r N f hr hv eta gamma he axis color mask check prepare C F P hP
    hcheck hprepare
  obtain ⟨t,e,ht,hev,hout,hp,hn,hc,hh⟩ :=
    command_eval s (s.unpack eta) (s.unpack gamma) axis color s.width M mask
      check prepare B P hStable hleaf d down running hinitial
  have hsum : B+11 = C+F+ClusterLifecycle.allowance M+13 := by dsimp [B]; omega
  change t ≤ (2*maskNodeCount n n)*(B+11)+3 at ht
  rw [hsum] at ht
  exact ⟨t,e,ht,hev,hout,hp,hn,hc,hh⟩

#print axioms scheduled_eval

#print axioms boundary_stable
#print axioms leaf_contract
#print axioms command_eval
end GIR.Complexity.ClusterAssignmentController
