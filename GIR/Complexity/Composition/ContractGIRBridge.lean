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

/-- The existing functional theorem's syntax and the contract syntax
preserve the same ordered clauses, literal signs and ambient dimension. -/
def asContract {n : Nat} (F : RawCNF n) : CNF :=
  ⟨n,F.map (List.map fun l => (l.variable,l.positive))⟩

theorem asContract_girInput (F : CNF) : asContract (girInput F) = F := by
  rcases F with ⟨n,cs⟩
  simp [asContract,girInput,List.map_map,Function.comp_def]

/-- The final acceptance theorem reduced to a GIR body execution theorem
and the concrete machine refinement. The body obligation uses the actual
rawCount specification already proved for uniformRun, not a new count.
The raw parser, wide branch and resource overhead are discharged. -/
theorem accepts_of_gir_runs
    (body : Stepped Raw Nat) (theMachine : Program)
    (K d c : Nat) (f g : Nat → Nat)
    (hf : SublinearExponent f) (hg : SublinearExponent g)
    (girRuns : ∀ n (F : RawCNF n), (∀ C ∈ F, C.length ≤ 3) →
      ∃ T S : Nat, body.Runs (n,toGIR F) T S (rawCount F) ∧
        T ≤ K*(n+(encodeCNF (asContract F)).length+3)^d*2^(f n) ∧
        S ≤ K*(n+(encodeCNF (asContract F)).length+3)^d*2^(g n))
    (lower : ∀ (F : CNF) (T S b : Nat),
      (counter body).Runs (encodeCNF F) T S b →
      HaltsWithin theMachine (encodeCNF F) (encodeAnswer b)
        (c*(T+1)*((encodeCNF F).length+S+1)^c)) :
    Accepts theMachine := by
  refine accepts_of_body_runs body theMachine K d c f g hf hg ?_ lower
  intro F hw
  have h := girRuns F.n (girInput F) (gir_width F hw)
  rw [asContract_girInput,input_eq,count_eq] at h
  exact h

#print axioms input_eq
#print axioms gir_width
#print axioms count_eq
#print axioms accepts_of_gir_runs
end GIR.Complexity.ContractGIRBridge
