import GIR.RobustRetrieval.Coefficient
import GIR.RobustRetrieval.Constant

/-! Integer linear operators for the occupied-copy RIR. -/
namespace GIR.Linear
open GIR.RobustRetrieval

theorem fold_mul (s : Mask) (f : Mask → Int) (z : Int) :
    signedFold s (fun u => f u*z) = signedFold s f*z := by
  simpa [Int.mul_comm,fold_zero] using fold_linear s (fun _ => 0) f z

/-- Finite weighted observations are linear in the observed values. -/
theorem weightedSum_linear (xs : List α) (w f g : α → Int) (z : Int) :
    (xs.map fun t => w t * (f t + z * g t)).sum =
      (xs.map fun t => w t * f t).sum + z * (xs.map fun t => w t * g t).sum := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [Int.mul_add,Int.mul_left_comm (w t) z,Int.mul_add]
    omega

theorem decode_linear (db : List Mask) (s : Mask) (d : Nat)
    (advice value : Mask → Int) :
    decode db s d (fun u _ => advice u) (fun t _ => value t) =
      constant s d advice + (db.map fun t => coefficient s t d * value t).sum := by
  unfold decode constant
  have hm : (db.map fun t => coefficient s t d * value t) =
      db.map (fun t => signedFold s (fun u =>
        (if weight u ≤ d then 0 else
          if disjoint u t && decide (d < miss s t) then (1 : Int) else 0)*value t)) := by
    apply List.map_congr_left
    intro t _
    rw [coefficient_eq_signedFold]
    exact (fold_mul s _ _).symm
  rw [hm, ← fold_sum, ← fold_add]
  apply fold_congr
  intro u _
  by_cases h : weight u ≤ d
  · simp [h]
    rw [GIR.FiniteSums.sum_map_zero,Int.add_zero]
  · simp only [h, dite_false, ite_false, Int.zero_add,farHint]
    congr 1
    apply List.map_congr_left
    intro t _
    by_cases hd : disjoint u t = true <;> by_cases hm : d < miss s t <;> simp [hd,hm]

theorem recover_linear (db : List Mask) (s : Mask) (d : Nat) (value : Mask → Int)
    (hn : db.Nodup) (hs : s ∈ db)
    (hw : ∀ t ∈ db, s.length = t.length ∧ weight s = weight t) :
    constant s d (hintAt db value) + (db.map fun t => coefficient s t d * value t).sum =
      value s := by
  rw [← decode_linear]
  exact decode_correct db s d value hn hs hw _ _ (by intros; rfl) (by intros; rfl)

/-- Exact recovery with the distance-based operator as the only coefficient
expression. No subset recurrence is needed downstream of this theorem. -/
theorem recover_distance (db : List Mask) (s : Mask) (d : Nat) (value : Mask → Int)
    (hn : db.Nodup) (hs : s ∈ db)
    (hw : ∀ t ∈ db, s.length = t.length ∧ weight s = weight t) :
    constant s d (hintAt db value) +
      (db.map fun t => distanceCoefficient (miss s t) d * value t).sum = value s := by
  have he : (db.map fun t => distanceCoefficient (miss s t) d * value t) =
      db.map (fun t => coefficient s t d * value t) := by
    apply List.map_congr_left
    intro t ht
    have h := (hw t ht).1
    simp [coefficient, h]
  rw [he]
  exact recover_linear db s d value hn hs hw

/-- Split a hint into two disjoint parts, including the case of equal labels. -/
theorem hint_split (db : List Mask) (value : Mask → Int) (u : Mask) (side : Mask → Bool) :
    hintAt db value u = hintAt db (fun t => if side t then value t else 0) u +
      hintAt db (fun t => if side t then 0 else value t) u := by
  unfold hintAt
  rw [← GIR.FiniteSums.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro t _
  cases hd : disjoint u t <;> cases hs : side t <;> simp [hd,hs]

#print axioms decode_linear
#print axioms recover_distance
#print axioms recover_linear
#print axioms hint_split
end GIR.Linear
