import GIR.Geography.PreparedSupport
import GIR.Algebra.Evaluation
import GIR.Geography.MarkedRetrieval
import GIR.Foundations.OccupiedLookup
import GIR.Foundations.IndexedBlocks

open GIR.Scheme

open GIR.Algebra

/-! Prepared hint and linear term representations, with their scalar evaluation bridge. -/
namespace GIR.Geography
open GIR.RobustRetrieval

private theorem fold_linear_atOne (ts : List LinearTerm) (axis : Nat)
    (remote : Bool) (x : Nat → Bool) (acc : Poly) :
    atOne (ts.foldl (fun a t =>
      if (t.degree[axis]! != 0) == remote && x t.varId then
        insertTerm t.degree t.coefficient a else a) acc) =
    atOne acc + (ts.map fun t =>
      if (t.degree[axis]! != 0) == remote && x t.varId then t.coefficient else 0).sum := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    split <;> simp_all [insert_atOne] <;> omega

theorem linearPart_atOne (p : Prepared) (eta : Hints) (axis : Nat) (remote : Bool)
    (i : Incidence) (x : Nat → Bool) :
    atOne (linearPart p eta axis remote i x) =
      (if remote then 0 else GIR.Linear.constant i.mask p.d
        (fun s => lookup p.keys eta[i.copy]! s)) +
      (i.terms.map fun t =>
        if (t.degree[axis]! != 0) == remote && x t.varId then t.coefficient else 0).sum := by
  unfold linearPart
  rw [fold_linear_atOne,scalar_atOne]

private theorem split_linear_sum (ts : List LinearTerm) (axis : Nat) (x : Nat → Bool) :
    (ts.map (fun t => if (t.degree[axis]! != 0) == false && x t.varId then
      t.coefficient else 0)).sum +
      (ts.map (fun t => if (t.degree[axis]! != 0) == true && x t.varId then
        t.coefficient else 0)).sum =
      (ts.map (fun t => if x t.varId then t.coefficient else 0)).sum := by
  rw [← GIR.FiniteSums.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro t _
  by_cases hd : t.degree[axis]?.getD 0 = 0 <;> cases hx : x t.varId <;> simp [List.getElem!_eq_getElem?_getD,hd,hx]

theorem linearParts_atOne (p : Prepared) (eta : Hints) (axis : Nat)
    (i : Incidence) (x : Nat → Bool) :
    atOne (linearPart p eta axis false i x) + atOne (linearPart p eta axis true i x) =
      GIR.Linear.constant i.mask p.d (fun s => lookup p.keys eta[i.copy]! s) +
        (i.terms.map fun t => if x t.varId then t.coefficient else 0).sum := by
  rw [linearPart_atOne,linearPart_atOne]
  simp only [Bool.false_eq_true,ite_false,ite_true,Int.zero_add]
  have h := split_linear_sum i.terms axis x
  omega

/-- This is the term list constructed by prepare, expressed without its
    enclosing flatMap. -/
def occupiedTerms (p : Placement) (d : Nat) (b : List Slot) (s : Slot) : List LinearTerm :=
  b.filterMap fun t =>
    let c := GIR.Linear.coefficient s.mask t.mask d
    if c == 0 then none else some
      ⟨t.edge.2,c,mismatches p.predicates[s.edge.1]! p.variables[t.edge.2]!⟩

/-- The genuine advice vector in occupied-copy order. -/
def preparedAdvice (p : Prepared) (x : Nat → Bool) : Hints :=
  p.blocks.map fun b => hintVector p.keys b x (fun _ => true)

/-- Definitional view of the actual incidence constructor. -/
def preparedSlot (p : Placement) (d : Nat) (f : GIR.CNF.Formula)
    (j : Nat) (b : List Slot) (s : Slot) : Incidence :=
  ⟨s.edge,j,s.mask,((f[s.edge.1]!).find? (fun l => l.1 == s.edge.2)).map Prod.snd |>.getD false,
    occupiedTerms p d b s⟩

end GIR.Geography
