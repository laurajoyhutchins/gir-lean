import GIR.Counting.AdviceEnumeration
import GIR.Counting.AdviceElimination
import GIR.Counting.SelectionTruncation
import GIR.Counting.GlobalMarkedExpansion

open GIR.Scheme

open GIR.Algebra

/-! Connect the actual streamed counter to the full marked polynomial
observations. No executable loop is replaced by a reference oracle. -/
namespace GIR.Counting
open GIR.RobustRetrieval MarkedExpansion ClusterEnumeration

private theorem foldl_additive (xs : List α) (step : Int → α → Int) (v : α → Int)
    (h : ∀ a ∈ xs, ∀ z, step z a = z + v a) (z : Int) :
    xs.foldl step z = z + (xs.map v).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih (fun b hb => h b (by simp [hb])),h a (by simp)]
    omega

/-- Exact unrolling of the three streamed loops, using the verified
high-weight-zero theorem for the inner mask fold. -/
theorem countWithScheme_eq_fullSelectionSum (s : Scheme I H) (n cap : Nat)
    (f : GIR.CNF.Formula) (h : SchemeValid s n cap f) :
    countWithScheme s cap =
      ((adviceVectors s.domains).map fun eta =>
        ((List.range s.width).map fun axis =>
          ((adviceVectors s.domains).map fun gamma =>
            ((words s.incidences.length).map fun m =>
              schemeContract s (s.unpack eta) (s.unpack gamma) axis cap m).sum).sum).sum).sum := by
  unfold countWithScheme countWithContraction countWithTraversal
  dsimp only
  rw [foldChoices_from_empty]
  have hstep (eta : List Int) (z : Int) :
      (List.range s.width).foldl (fun acc axis =>
        foldChoices (fun gamma sum =>
          foldMasks (fun m sum => sum + schemeContract s (s.unpack eta) (s.unpack gamma) axis cap m)
            s.incidences.length cap [] sum) s.domains [] acc) z =
      z + ((List.range s.width).map fun axis =>
        ((adviceVectors s.domains).map fun gamma =>
          ((words s.incidences.length).map fun m =>
            schemeContract s (s.unpack eta) (s.unpack gamma) axis cap m).sum).sum).sum := by
    apply foldl_additive
    intro axis ha acc
    rw [foldChoices_from_empty]
    apply foldl_additive
    intro gamma _ sum
    exact foldMasks_schemeContract_eq_fullSum s h (s.unpack eta) (s.unpack gamma)
      axis (List.mem_range.mp ha) sum
  have he := foldl_additive (adviceVectors s.domains)
    (fun acc eta => (List.range s.width).foldl (fun a axis =>
      foldChoices (fun gamma sum => foldMasks (fun m sum =>
        sum + schemeContract s (s.unpack eta) (s.unpack gamma) axis cap m)
          s.incidences.length cap [] sum) s.domains [] a) acc)
    (fun eta => ((List.range s.width).map fun axis =>
      ((adviceVectors s.domains).map fun gamma =>
        ((words s.incidences.length).map fun m =>
          schemeContract s (s.unpack eta) (s.unpack gamma) axis cap m).sum).sum).sum)
    (fun eta _ z => hstep eta z) 0
  simpa only [Int.zero_add] using he

private theorem sum_swap_three (xs : List α) (ys : List β) (zs : List γ)
    (f : α → β → γ → Int) :
    (xs.map fun x => (ys.map fun y => (zs.map fun z => f x y z).sum).sum).sum =
      (zs.map fun z => (xs.map fun x => (ys.map fun y => f x y z).sum).sum).sum := by
  calc
    _ = (xs.map fun x => (zs.map fun z => (ys.map fun y => f x y z).sum).sum).sum := by
      congr 1
      apply List.map_congr_left
      intro x _
      exact int_sum_swap ys zs (f x)
    _ = _ := int_sum_swap xs zs (fun x z => (ys.map fun y => f x y z).sum)

/-- Remove both enumerated advice fibres and all mask loops, at the
coefficient observation boundary. Each global assignment appears once. -/
theorem countWithScheme_eq_sum_ownedMarkedCoefficients (s : Scheme I H) (n cap : Nat)
    (f : GIR.CNF.Formula) (h : SchemeValid s n cap f) :
    countWithScheme s cap =
      ((words s.variables.length).map fun w =>
        ((List.range s.width).map fun axis =>
          ownedSum cap axis (schemeMarkedReference s (s.advice (wordAssignment s w))
            axis (wordAssignment s w))).sum).sum := by
  rw [countWithScheme_eq_fullSelectionSum s n cap f h]
  let D := adviceVectors s.domains
  let A := List.range s.width
  let M := words s.incidences.length
  let W := words s.variables.length
  let C := fun (axis : Nat) (eta gamma : List Int) (m : Mask) =>
    schemeContract s (s.unpack eta) (s.unpack gamma) axis cap m
  let U := fun (axis : Nat) (m w : Mask) =>
    ownedSum cap axis (globalUnchecked s (s.advice (wordAssignment s w)) axis m (wordAssignment s w))
  change (D.map fun eta => (A.map fun axis => (D.map fun gamma =>
      (M.map (C axis eta gamma)).sum).sum).sum).sum = _
  rw [int_sum_swap D A (fun eta axis => (D.map fun gamma => (M.map (C axis eta gamma)).sum).sum)]
  calc
    _ = (A.map fun axis => (M.map fun m => (D.map fun eta =>
          (D.map fun gamma => C axis eta gamma m).sum).sum).sum).sum := by
      congr 1
      apply List.map_congr_left
      intro axis _
      exact sum_swap_three D D M (C axis)
    _ = (A.map fun axis => (M.map fun m => (W.map (U axis m)).sum).sum).sum := by
      congr 1
      apply List.map_congr_left
      intro axis ha
      congr 1
      apply List.map_congr_left
      intro m _
      exact schemeContract_sum_advice_eq_genuineAssignmentSum s n cap f h axis (List.mem_range.mp ha) m
    _ = (A.map fun axis => (W.map fun w => (M.map fun m => U axis m w).sum).sum).sum := by
      congr 1
      apply List.map_congr_left
      intro axis _
      exact int_sum_swap M W (U axis)
    _ = (W.map fun w => (A.map fun axis => (M.map fun m => U axis m w).sum).sum).sum :=
      int_sum_swap A W (fun axis w => (M.map fun m => U axis m w).sum)
    _ = _ := by
      congr 1
      apply List.map_congr_left
      intro w _
      congr 1
      apply List.map_congr_left
      intro axis ha
      have he := markedReference_equiv_sum_globalUnchecked s n cap f h (s.advice (wordAssignment s w))
        axis (List.mem_range.mp ha) (wordAssignment s w)
      have ho := ownedSum_congr cap axis he
      simp only [ownedSum_observe, observe_sumPolys, List.map_map] at ho
      change (M.map fun m => U axis m w).sum = _
      unfold U
      simp only [ownedSum_observe]
      exact ho.symm

#print axioms countWithScheme_eq_fullSelectionSum
#print axioms countWithScheme_eq_sum_ownedMarkedCoefficients
end GIR.Counting
