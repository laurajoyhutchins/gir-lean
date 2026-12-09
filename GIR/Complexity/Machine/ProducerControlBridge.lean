import GIR.Complexity.Machine.ProducerChoiceExecution
import GIR.Complexity.Enumeration.EnumerationPrefixes

namespace GIR.Complexity.ProducerControl
open GIR.Counting GIR.Geography

/-- Transport the physical natural digit traversal to the source's integer advice.
This preserves order and multiplicity, not just the cardinality. -/
theorem choice_map_fold (g : α → γ) (f : List γ → β → β)
    (ds : List (List α)) (pre : List α) (z : β) :
    foldChoices (fun w a => f (w.map g) a) ds pre z =
      foldChoices f (ds.map (List.map g)) (pre.map g) z := by
  induction ds generalizing pre z with
  | nil => simp [foldChoices,List.map_reverse]
  | cons dom ds ih =>
    simp only [List.map_cons,foldChoices,List.foldl_map]
    congr 1
    funext a v
    simpa using ih (v::pre) a

/-- A single radix is an ordinary increasing axis or color loop. -/
theorem choice_singleton_fold (f : Nat → β → β) (m : Nat) (z : β) :
    foldChoices (fun w a => f (w.headD 0) a) [List.range m] [] z =
      (List.range m).foldl (fun a v => f v a) z := by
  rfl

/-- Size of the unary-delimited archive, with a delimiter per coordinate. -/
theorem radixWords_length (ds : List Nat) :
    (radixWords ds).length = ds.sum+ds.length := by
  induction ds with
  | nil => rfl
  | cons m ds ih =>
    change (radixWord m ++ radixWords ds).length = _
    rw [List.length_append,ih]
    simp [radixWord]
    omega

private theorem radix_prod_pos (ds : List Nat) (h : ∀ d ∈ ds, 0 < d) : 0 < ds.prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    exact Nat.mul_pos (h d (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- Nonempty radices allow the node count to be charged to the existing
Cartesian-product envelope. Empty domains are handled by the exact walk,
not by this inequality. -/
theorem choiceNodes_le (ds : List Nat) (h : ∀ d ∈ ds, 0 < d) :
    choiceNodes ds ≤ (ds.length+1)*ds.prod := by
  induction ds with
  | nil => simp [choiceNodes]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    have hp := radix_prod_pos ds (fun x hx => h x (by simp [hx]))
    have hprod := Nat.mul_pos hd hp
    have hmul := Nat.mul_le_mul_left d ht
    rw [show d*((ds.length+1)*ds.prod) = (ds.length+1)*(d*ds.prod) by ac_rfl] at hmul
    simp only [choiceNodes,List.length_cons,List.prod_cons]
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- Polynomial controller overhead after separating the service allowance
from the input's exact archive length. -/
theorem choice_budget_le (ds : List Nat) (h : ∀ d ∈ ds, 0 < d) (B : Nat) :
    (2*choiceNodes ds)*(B+3*ds.sum+13)+3 ≤
      (2*((ds.length+1)*ds.prod))*(B+3*ds.sum+13)+3 := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (choiceNodes_le ds h))) 3

theorem prepared_advice_fold (p : Prepared) (f : List Int → β → β) (z : β) :
    foldChoices (fun w a => f (w.map Int.ofNat) a)
      ((adviceRadices p).map List.range) [] z =
      foldChoices f (hintDomains p) [] z := by
  simpa only [List.map_map,Function.comp_def,List.map_nil,advice_domains] using
    choice_map_fold Int.ofNat f ((adviceRadices p).map List.range) [] z

theorem adviceRadices_pos (p : Prepared) : ∀ m ∈ adviceRadices p, 0 < m := by
  intro m hm
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hm
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  omega

theorem choiceNodes_eq_adviceNodeCount (ds : List Nat) :
    choiceNodes ds = GIR.Complexity.adviceNodeCount
      (ds.map (fun m => (List.range m).map Int.ofNat)) := by
  induction ds with
  | nil => rfl
  | cons m ds ih =>
    simp [choiceNodes,GIR.Complexity.adviceNodeCount,ih]

theorem prepared_choiceNodes (p : Prepared) :
    choiceNodes (adviceRadices p) = GIR.Complexity.adviceNodeCount (hintDomains p) := by
  rw [choiceNodes_eq_adviceNodeCount,advice_domains]

#print axioms choice_map_fold
#print axioms choice_singleton_fold
#print axioms radixWords_length
#print axioms choiceNodes_le
#print axioms choice_budget_le
#print axioms prepared_advice_fold
#print axioms adviceRadices_pos
#print axioms prepared_choiceNodes
end GIR.Complexity.ProducerControl
