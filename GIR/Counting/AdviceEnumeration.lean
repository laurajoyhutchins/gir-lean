import GIR.Counting.SchemeCounter
import GIR.Scheme.AdviceDomain

open GIR.Scheme

open GIR.Algebra

/-! Exact correspondence of streamed advice enumeration to the finite
Cartesian product in the mathematical scheme contract. -/
namespace GIR.Counting

/-- The executable fold visits precisely the specified advice vectors,
in the same order and with the same multiplicity. No commutativity or
additivity of the accumulator is assumed. -/
theorem foldChoices_exact (f : List Int → β → β) (ds : List (List Int))
    (prefixRev : List Int) (z : β) :
    foldChoices f ds prefixRev z =
      (adviceVectors ds).foldl (fun a eta => f (prefixRev.reverse ++ eta) a) z :=
  foldChoices_cartesian f ds prefixRev z

/-- Starting with an empty prefix is exactly the executable call site. -/
theorem foldChoices_from_empty (f : List Int → β → β) (ds : List (List Int))
    (z : β) :
    foldChoices f ds [] z = (adviceVectors ds).foldl (fun a eta => f eta a) z := by
  simpa using foldChoices_exact f ds [] z

/-- An identity callback leaves the streamed Cartesian traversal unchanged. -/
theorem foldChoices_id (f : List α → β → β) (ds : List (List α)) (prefixRev : List α) (z : β)
    (h : ∀ a b, f a b = b) : foldChoices f ds prefixRev z = z := by
  rw [foldChoices_cartesian]
  simp only [h]
  generalize GIR.cartesianWords ds = xs
  induction xs <;> simp_all

#print axioms foldChoices_id
#print axioms foldChoices_exact
#print axioms foldChoices_from_empty

end GIR.Counting
