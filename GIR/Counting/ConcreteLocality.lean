import GIR.Counting.LocalAssignments
import GIR.Geography.FiniteLocality

open GIR.Algebra

/-! Concrete compatibility lemmas for locality. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Geography

def FiniteAgree (p : Prepared) (axis color : Nat) (x y : Nat → Bool) : Prop :=
  ∀ j < p.placement.variables.length, p.placement.variables[j]![axis]! = color → x j = y j

theorem finite_color_bound (p : Prepared) (n m : Nat) (h : FiniteLocality p n m)
    (j axis : Nat) (hj : j < p.placement.variables.length) (ha : axis < 2*p.placement.k) :
    p.placement.variables[j]![axis]! < p.placement.g := by
  have hmem : p.placement.variables[j]! ∈ p.placement.variables := by
    rw [getElem!_pos p.placement.variables j hj]
    exact List.getElem_mem hj
  have hv := h.addresses _ (List.mem_append_left _ hmem)
  have hi : axis < (p.placement.variables[j]!).length := by omega
  rw [getElem!_pos (p.placement.variables[j]!) axis hi]
  exact hv.2 _ (List.getElem_mem hi)

theorem finite_local_linear (p : Prepared) (n m : Nat) (h : FiniteLocality p n m)
    (eta : Hints) (axis : Nat) (ha : axis < 2*p.placement.k) (i : Incidence)
    (hi : i ∈ p.incidences) (x y : Nat → Bool)
    (hx : FiniteAgree p axis p.placement.predicates[i.edge.1]![axis]! x y) :
    linearPart p eta axis false i x = linearPart p eta axis false i y := by
  apply linearPart_congr
  intro t ht hr
  have hz : t.degree[axis]! = 0 := by simpa using hr
  have hm := h.markers i hi t ht axis ha
  rw [hz] at hm
  have he : (p.placement.predicates[i.edge.1]![axis]! ==
      p.placement.variables[t.varId]![axis]!) = true := by
    split at hm
    · assumption
    · omega
  exact hx t.varId (by rw [h.lengths.1]; exact h.terms i hi t ht) (beq_iff_eq.mp he).symm

theorem finite_remote_linear (p : Prepared) (n m cap : Nat) (h : FiniteLocality p n m)
    (hs : supportOK p cap = true) (eta : Hints) (axis : Nat)
    (ha : axis < 2*p.placement.k) (i : Incidence) (hi : i ∈ p.incidences)
    (x y : Nat → Bool)
    (hx : FiniteAgree p axis p.placement.variables[i.edge.2]![axis]! x y) :
    linearPart p eta axis true i x = linearPart p eta axis true i y := by
  apply linearPart_congr
  intro t ht hr
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).1 i hi
  have hc' := List.all_eq_true.mp hc t ht
  have hc'' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc').2 axis
    (List.mem_range.mpr ha)
  apply hx t.varId (by rw [h.lengths.1]; exact h.terms i hi t ht)
  rcases Bool.or_eq_true_iff.mp hc'' with hl | hr'
  · have hm := h.markers i hi t ht axis ha
    have he := (beq_iff_eq.mp hl).symm
    rw [he] at hm
    simp only [BEq.rfl,ite_true] at hm
    rw [hm] at hr
    contradiction
  · exact beq_iff_eq.mp hr'

theorem finite_clause_local (p : Prepared) (n m : Nat) (h : FiniteLocality p n m)
    (eta : Hints) (axis row : Nat) (ha : axis < 2*p.placement.k)
    (selected : List (Incidence × Bool))
    (hs : ∀ z ∈ selected, z.1 ∈ p.incidences) (x y : Nat → Bool)
    (hx : FiniteAgree p axis p.placement.predicates[row]![axis]! x y) :
    clausePart p eta axis row selected x = clausePart p eta axis row selected y := by
  apply clausePart_congr
  intro z hz he
  apply finite_local_linear p n m h eta axis ha z.1 (hs z hz) x y
  rw [he]
  exact hx

/-- The joined global assignment agrees with the actual local lookup. -/
theorem join_agrees (p : Prepared) (axis color : Nat) (bs : Nat → Mask) :
    FiniteAgree p axis color (joinAssignment p axis bs)
      (readBits (clusterVars p axis color) (bs color)) := by
  intro j _ hc
  unfold joinAssignment
  dsimp only
  rw [hc]

#print axioms finite_color_bound
#print axioms finite_local_linear
#print axioms finite_remote_linear
#print axioms finite_clause_local
#print axioms join_agrees

end GIR.Counting
