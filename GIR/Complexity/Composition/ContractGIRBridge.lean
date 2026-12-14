import GIR.Complexity.Composition.RawCounter
import GIR.SAT.Sparsification.RawModelCount
import GIR.CNF.Semantics
import GIR.Complexity.Composition.Acceptance

/-! The acceptance counter and the already-proved GIR functional theorem
use different assignment enumeration orders. Transport the count, not the
execution, across this boundary. -/
namespace GIR.Complexity.ContractGIRBridge
open Groundwork GIR.Contract.V1 GIR.Complexity.ContractInput GIR.Complexity.RawCounter
open GIR.Complexity.PolyTUniformHost
open GIR.SAT.Sparsification GIR.RobustRetrieval GIR.ModelSpace
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

def girInput (F : CNF) : RawCNF F.n :=
  F.clauses.map (List.map fun l => ⟨l.1,l.2⟩)

theorem input_eq (F : CNF) : toGIR (girInput F) = (raw F).2 := by
  simp [toGIR,girInput,raw,List.map_map,Function.comp_def]

theorem gir_width (F : CNF) (h : width3 F) : ∀ C ∈ girInput F, C.length ≤ 3 := by
  intro C hC
  obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
  simpa using h D hD

theorem assignments_mem (n : Nat) (w : Word) : w ∈ assignments n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [assignments]
  | succ n ih =>
    cases w with
    | nil => simp [assignments]
    | cons b w => cases b <;> simp [assignments, List.mem_flatMap, ih]

theorem assignments_nodup (n : Nat) : (assignments n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [assignments, List.nodup_flatMap]
    constructor
    · intro w _; simp
    · apply ih.imp
      intro a b hab
      change List.Disjoint [false::a,true::a] [false::b,true::b]
      simp [List.disjoint_left,hab]

theorem raw_satisfaction_eq (F : CNF) (w : Word) :
    evalList (fun j => w[j]!) (raw F).2 = satisfies F w := by
  change _ = satisfies F w
  rw [← evalRaw_eq]
  simp [evalRaw,evalList,List.getElem!_eq_getElem?_getD]

theorem count_eq (F : CNF) : rawCount (girInput F) = cnfCount F := by
  classical
  rw [← count_toGIR (girInput F)]
  unfold cnfCount
  apply indexedCount_eq_list (assignments F.n) _ _ (assignments_mem F.n)
    (assignments_nodup F.n)
  intro a
  rw [← raw_satisfaction_eq, ← input_eq]
  exact encode_eval (girInput F) a

/-- The intrinsic model space of a contract formula: malformed assignments
are unrepresentable. The executable word counter remains unchanged. -/
abbrev Model (F : CNF) :=
  Satisfying (Assignment F.n) (fun a => satisfies F (encodeAssignment a))

/-- Model-space transport is independent of the enumeration used for counting. -/
def modelEquiv (F : CNF) :
    Model F ≃ { w : SizedWord F.n // satisfies F w.val = true } :=
  modelWordEquiv F.n (satisfies F)

/-- Contract and GIR syntax denote the same canonical model space;
the equivalence keeps every assignment unchanged. -/
def contractModelEquiv (F : CNF) :
    Model F ≃ GIR.CNF.Model F.n (raw F).2 :=
  predicateEquiv (Equiv.refl (Assignment F.n)) _ _ (fun a =>
    raw_satisfaction_eq F (encodeAssignment a))

theorem cnfCount_eq_card_models (F : CNF) :
    cnfCount F = Fintype.card (Model F) :=
  (indexedModelCard_eq_list (assignments F.n)
    (fun a => satisfies F (encodeAssignment a)) (satisfies F)
    (assignments_mem F.n) (assignments_nodup F.n) (fun _ => rfl)).symm

#print axioms contractModelEquiv
#print axioms cnfCount_eq_card_models
#print axioms modelEquiv

#print axioms input_eq
#print axioms gir_width
#print axioms count_eq
end GIR.Complexity.ContractGIRBridge
