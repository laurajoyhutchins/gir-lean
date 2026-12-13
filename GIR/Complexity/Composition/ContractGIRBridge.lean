import GIR.Complexity.Composition.RawCounter
import GIR.SAT.Sparsification.RawModelCount
import GIR.Complexity.Composition.Acceptance

/-! The acceptance counter and the already-proved GIR functional theorem
use different assignment enumeration orders. Transport the count, not the
execution, across this boundary. -/
namespace GIR.Complexity.ContractGIRBridge
open Groundwork GIR.Contract.V1 GIR.Complexity.ContractInput GIR.Complexity.RawCounter
open GIR.Complexity.PolyTUniformHost
open GIR.SAT.Sparsification GIR.RobustRetrieval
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

theorem count_eq (F : CNF) : rawCount (girInput F) = cnfCount F := by
  classical
  rw [rawCount_eq_listModelCount,input_eq]
  unfold listModelCount cnfCount
  let p := satisfies F
  have hPred (w : Word) : evalList (fun j => w[j]!) (raw F).2 = p w := by
    change _ = satisfies F w
    rw [← evalRaw_eq]
    simp [evalRaw,evalList,List.getElem!_eq_getElem?_getD]
  have hPred' : (fun w : Word => evalList (fun j => w[j]!) (raw F).2) = p := funext hPred
  rw [hPred']
  have ha : ((assignments F.n).filter p).Nodup := List.Nodup.sublist List.filter_sublist (assignments_nodup F.n)
  have hw : ((GIR.RobustRetrieval.words F.n).filter p).Nodup := List.Nodup.sublist List.filter_sublist (words_nodup F.n)
  have he : ((GIR.RobustRetrieval.words F.n).filter p).toFinset = ((assignments F.n).filter p).toFinset := by
    ext w
    simp only [List.mem_toFinset,List.mem_filter,GIR.RobustRetrieval.mem_words,assignments_mem]
  change ((GIR.RobustRetrieval.words F.n).filter p).length = ((assignments F.n).filter p).length
  rw [← List.toFinset_card_of_nodup hw,← List.toFinset_card_of_nodup ha,he]

#print axioms input_eq
#print axioms gir_width
#print axioms count_eq
end GIR.Complexity.ContractGIRBridge
