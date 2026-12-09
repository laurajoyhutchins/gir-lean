import GIR.Complexity.Parameters.ScheduledBudgets
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Exact node counts for the streamed advice traversal, including
internal nodes and leaves. Nonemptiness is proved for the actual hint
domains. These are structural charges, not bit costs. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval

def adviceNodeCount (ds : List (List α)) : Nat :=
  match ds with
  | [] => 1
  | dom::rest => 1+dom.length*adviceNodeCount rest

/-- Replay the actual recursive choice traversal with one node charge
per call. The accumulator and callback are otherwise unchanged. -/
def foldChoicesReceipt (f : List α → β → β) :
    List (List α) → List α → β → β × Nat
  | [], rev, z => (f rev.reverse z,1)
  | dom::rest, rev, z =>
    dom.foldl (fun acc v =>
      let out := foldChoicesReceipt f rest (v::rev) acc.1
      (out.1,acc.2+out.2)) (z,1)

private theorem foldl_pair_project (xs : List α) (step : β → α → β)
    (cost : Nat) (z : β) (t : Nat) :
    xs.foldl (fun a x => (step a.1 x,a.2+cost)) (z,t) =
      (xs.foldl step z,t+xs.length*cost) := by
  induction xs generalizing z t with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    congr 1
    omega

theorem foldChoicesReceipt_exact (f : List α → β → β)
    (ds : List (List α)) (rev : List α) (z : β) :
    foldChoicesReceipt f ds rev z =
      (foldChoices f ds rev z,adviceNodeCount ds) := by
  induction ds generalizing rev z with
  | nil => rfl
  | cons dom rest ih =>
    simp only [foldChoicesReceipt,foldChoices,adviceNodeCount,ih]
    exact foldl_pair_project dom (fun a v => foldChoices f rest (v::rev) a)
      (adviceNodeCount rest) z 1

theorem domainCard_pos (ds : List (List α))
    (h : ∀ d ∈ ds, d ≠ []) : 0 < domainCard ds := by
  induction ds with
  | nil => simp [domainCard]
  | cons d ds ih =>
    have hd : 0 < d.length := by
      by_contra hn
      exact h d (by simp) (List.length_eq_zero_iff.mp (by omega))
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    exact Nat.mul_pos hd ht

theorem adviceNodeCount_le (ds : List (List α))
    (h : ∀ d ∈ ds, d ≠ []) :
    adviceNodeCount ds ≤ (ds.length+1)*domainCard ds := by
  induction ds with
  | nil => simp [adviceNodeCount,domainCard]
  | cons d ds ih =>
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    have hp := domainCard_pos (d::ds) h
    have hm := Nat.mul_le_mul_left d.length ht
    simp only [adviceNodeCount,List.length_cons,domainCard,List.map_cons,List.prod_cons] at hp ⊢
    have he : d.length*((ds.length+1)*domainCard ds) =
        (ds.length+1)*(d.length*domainCard ds) := by ring
    rw [he] at hm
    change 1+d.length*adviceNodeCount ds ≤ (ds.length+1+1)*(d.length*domainCard ds)
    rw [Nat.add_mul,Nat.one_mul]
    change 0 < d.length*domainCard ds at hp
    omega

theorem hintDomains_nonempty (p : Prepared) :
    ∀ dom ∈ hintDomains p, dom ≠ [] := by
  intro dom hd
  unfold hintDomains at hd
  obtain ⟨b,hb,hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨key,hkey,rfl⟩ := List.mem_map.mp hd
  intro hz
  have hh := congrArg List.length hz
  simp at hh

theorem preparedAdviceNodeCount_le (p : Prepared) :
    adviceNodeCount (hintDomains p) ≤
      (p.blocks.length*p.keys.length+1)*domainCard (hintDomains p) := by
  simpa [hintDomains_width] using
    adviceNodeCount_le (hintDomains p) (hintDomains_nonempty p)

theorem scheduledAdviceNodeCount_le (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : GIR.Geography.validGraph n (f.map (List.map Prod.fst)) = true) :
    let p := scheduledPrepared a b g n f
    adviceNodeCount (hintDomains p) ≤
      (p.blocks.length*p.keys.length+1)*2^(a*n/b) := by
  exact (preparedAdviceNodeCount_le _).trans
    (Nat.mul_le_mul_left _ (scheduled_domainCard_le a b g n f ha hab hg hv))

#print axioms foldChoicesReceipt_exact
#print axioms domainCard_pos
#print axioms adviceNodeCount_le
#print axioms hintDomains_nonempty
#print axioms preparedAdviceNodeCount_le
#print axioms scheduledAdviceNodeCount_le
end GIR.Complexity
