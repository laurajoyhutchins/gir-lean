import GIR.Counting.DegreeAccounting

open GIR.Algebra

namespace GIRTests
open GIR.Counting

-- Signed, noncancelled high-coordinate product; the cutoff cannot retain it.
example : product 2 [[([1,0],-3)],[([1,2],2)]] = [([2,2],-6)] := by decide
example : (product 2 [[([1,0],-3)],[([1,2],2)]]).filter
    (fun (e,_) => owner 1 e == some 0) = [] := by decide
-- The same term survives at the inclusive boundary.
example : (product 2 [[([1,0],-3)],[([1,2],2)]]).filter
    (fun (e,_) => owner 2 e == some 0) = [([2,2],-6)] := by decide
-- Cancellation is permitted but not needed to establish support exclusion.
example : add [([2,2],-6)] [([2,2],6)] = [] := by decide
example : product 2 [] = [([0,0],1)] := by decide
example : product 2 [[([1,0],-3)],[]] = [] := by decide

-- Exercise the universal bound on signed factors, not just its computation.
example : DegreeBounds 2 0 4 2 (product 2 [[([1,0],-3)],[([1,2],2)]]) := by
  have h : ∀ t ∈ ([([([1,0],-3)],1,1),([([1,2],2)],3,1)] : List (Poly × Nat × Nat)),
      DegreeBounds 2 0 t.2.1 t.2.2 t.1 := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [DegreeBounds,StoredExponentsSatisfy]
  exact degreeBounds_product_map 2 0
    ([([([1,0],-3)],1,1),([([1,2],2)],3,1)] : List (Poly × Nat × Nat))
    Prod.fst (fun t => t.2.1) (fun t => t.2.2) h

-- Width is the projection of the same structural support invariant.
example {w a hi lo : Nat} {p : Poly} (h : DegreeBounds w a hi lo p) : WidthOK w p :=
  degreeBounds_width h

-- Repeated factors are charged separately, even if their values coincide.
example : DegreeBounds 2 0 4 2 (product 2 ([[([1,1],-3)], [([1,1],-3)]] : List Poly)) := by
  have h : ∀ p ∈ ([[([1,1],-3)], [([1,1],-3)]] : List Poly),
      DegreeBounds 2 0 2 1 p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [DegreeBounds, StoredExponentsSatisfy]
  exact degreeBounds_product_map 2 0 _ id (fun _ => 2) (fun _ => 1) h

-- Additive time and peak workspace compose differently, with the same fold.
example (xs : List (Nat × Nat)) (init : Nat × Nat) :
    xs.foldl (fun s x => (s.1 + x.1, max s.2 x.2)) init =
      (init.1 + (xs.map Prod.fst).sum, max init.2 ((xs.map Prod.snd).foldr max 0)) := by
  have h := GIR.ResourceAlgebra.foldl_preserves
    (GIR.ResourceAlgebra.natAdd.product GIR.ResourceAlgebra.natMax)
    xs (fun (s : Nat × Nat) x => (s.1 + x.1, max s.2 x.2)) id
    (fun s q => s = q) init init rfl
    (fun x _ s q hs => by subst s; rfl)
  change xs.foldl (fun s x => (s.1 + x.1, max s.2 x.2)) init =
    (init.1 + ((GIR.ResourceAlgebra.natAdd.product GIR.ResourceAlgebra.natMax).total id xs).1,
      max init.2 ((GIR.ResourceAlgebra.natAdd.product GIR.ResourceAlgebra.natMax).total id xs).2) at h
  simpa only [GIR.ResourceAlgebra.total_product, GIR.ResourceAlgebra.total_natAdd,
    GIR.ResourceAlgebra.total_natMax, id_eq] using h

example : (GIR.ResourceAlgebra.natAdd.product GIR.ResourceAlgebra.natMax).total
    id [(3, 5), (3, 5), (2, 1)] = (8, 5) := by decide

end GIRTests
