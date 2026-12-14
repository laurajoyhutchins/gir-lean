import GIR.Algebra.CoefficientAlgebra
import GIR.Counting.SchemeCounter
import GIR.Foundations.FiniteSums
import GIR.Foundations.FiniteEnumeration

open GIR.Scheme

open GIR.Algebra

/-! Exact coefficient-level expansion of the actual independent cluster sums.
    Exponentially large expansion lists are proof specifications only. -/
namespace GIR.Counting
open GIR.RobustRetrieval

theorem observe_sumPolys (w : Exponent → Int) (ps : List Poly) :
    observe w (sumPolys ps) = (ps.map (observe w)).sum := by
  unfold sumPolys
  have h := GIR.ResourceAlgebra.foldl_observe_sum ps add (observe w) (observe w) []
    (fun p _ a => observe_add w a p)
  simpa [observe] using h

/-- Multiplication distributes over an arbitrary finite sum, with no
    assumption that the input polynomials are normalized. -/
theorem observe_mul_sum (w : Exponent → Int) (p : Poly) (ps : List Poly) :
    observe w (mul p (sumPolys ps)) = (ps.map fun q => observe w (mul p q)).sum := by
  rw [polyEq_mul_comm p (sumPolys ps) w,observe_mul,observe_sumPolys]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [polyEq_mul_comm p q w,observe_mul]

/-- Push a test functional through the actual left-associated product. -/
def foldWeight (w : Exponent → Int) : List Poly → Exponent → Int
  | [] => w
  | q::qs => fun e => observe (fun f => foldWeight w qs (List.zipWith (·+·) e f)) q

theorem observe_fold_mul (w : Exponent → Int) (ps : List Poly) (acc : Poly) :
    observe w (ps.foldl mul acc) = observe (foldWeight w ps) acc := by
  induction ps generalizing acc with
  | nil => rfl
  | cons q qs ih =>
    rw [List.foldl_cons,ih,observe_mul]
    rfl

/-- Specification of independent choices of one local contribution per
    cluster. The actual countPrepared never constructs this list. -/
def expandProducts (acc : Poly) : List (List Poly) → List Poly
  | [] => [acc]
  | dom::rest => dom.flatMap fun q => expandProducts (mul acc q) rest

/-- Label the expanded products by the actual tuple of chosen words. -/
theorem expandProducts_choices (cs : List α) (dom : α → List β)
    (f : α → β → Poly) (acc : Poly) :
    expandProducts acc (cs.map fun c => (dom c).map (f c)) =
      (GIR.cartesianWords (cs.map dom)).map
        (fun bs => (List.zipWith f cs bs).foldl mul acc) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,expandProducts,GIR.cartesianWords,List.flatMap_map,List.map_flatMap]
    apply congrArg (fun g => (dom c).flatMap g)
    funext b
    rw [ih,List.map_map]
    rfl

theorem observe_product_expansion (w : Exponent → Int)
    (ds : List (List Poly)) (acc : Poly) :
    observe w ((ds.map sumPolys).foldl mul acc) =
      ((expandProducts acc ds).map (observe w)).sum := by
  induction ds generalizing acc with
  | nil => simp [expandProducts]
  | cons dom ds ih =>
    simp only [List.map_cons,List.foldl_cons,expandProducts]
    rw [observe_fold_mul,observe_mul_sum,GIR.FiniteSums.sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro q _
    rw [← observe_fold_mul,ih]

private theorem fold_conditional (xs : List α) (test : α → Bool)
    (f : α → Poly) (acc : Poly) :
    xs.foldl (fun acc x => if test x then add acc (f x) else acc) acc =
      (xs.map fun x => if test x then f x else []).foldl add acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,List.map_cons]
    cases h : test x <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact ih acc
    · exact ih (add acc (f x))

theorem schemeContract_observe (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : GIR.RobustRetrieval.Mask) :
    schemeContract s eta gamma axis cap selection =
      observe (fun e => if owner cap e == some axis then 1 else 0)
        (product (s.width) ((List.range s.colors).map fun color =>
          schemeClusterSum s eta gamma axis color (s.incidences.zip selection))) :=
  ownedSum_observe _ _ _

/-- Ignore advice checks only in the mathematical specification. -/
def uncheckedFactor (s : Scheme I H) (eta : H) (axis color : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) : Poly :=
  let rows := (List.range s.predicates.length).filter fun i =>
    s.predicates[i]![axis]! == color
  let remotes := selected.filter fun (i,b) => b &&
    s.variables[(s.edge i).2]![axis]! == color
  product (s.width)
    (rows.map (fun i => schemeClausePart s eta axis i selected x) ++
      remotes.map (fun (i,_) => schemeLinearPart s eta axis true i x))

/-- The actual cluster factor before summing its local assignments. -/
def checkedFactor (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) : Poly :=
  if s.localChecks eta gamma axis color x then
    uncheckedFactor s eta axis color selected x
  else []

/-- Each element is exactly the contribution of one assignment used by
    clusterSum, including a zero contribution on failed localChecks. -/
def schemeContributions (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) : List Poly :=
  let vars := (List.range s.variables.length).filter fun j =>
    s.variables[j]![axis]! == color
  (words vars.length).map fun bits =>
    checkedFactor s eta gamma axis color selected
      (fun j => (vars.zip bits).any (fun (v,b) => v == j && b))

theorem schemeClusterSum_expansion (s : Scheme I H) (eta gamma : H)
    (axis color : Nat) (selected : List (I × Bool)) :
    schemeClusterSum s eta gamma axis color selected =
      sumPolys (schemeContributions s eta gamma axis color selected) := by
  unfold schemeClusterSum sumPolys schemeContributions checkedFactor uncheckedFactor
  exact fold_conditional _ _ _ _

/-- The exact scalar returned by contract is the owned coefficient sum
    over the Cartesian product of the actual local contributions.
    No global-assignment correspondence is assumed or claimed here. -/
theorem schemeContract_cartesian (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) :
    let ds := (List.range s.colors).map fun color =>
      schemeContributions s eta gamma axis color (s.incidences.zip selection)
    schemeContract s eta gamma axis cap selection =
      ((expandProducts (scalar (s.width) 1) ds).map
        (ownedSum cap axis)).sum := by
  let ds := (List.range s.colors).map fun color =>
    schemeContributions s eta gamma axis color (s.incidences.zip selection)
  change schemeContract s eta gamma axis cap selection =
    ((expandProducts (scalar (s.width) 1) ds).map (ownedSum cap axis)).sum
  rw [schemeContract_observe]
  have he : (List.range s.colors).map (fun color =>
      schemeClusterSum s eta gamma axis color (s.incidences.zip selection)) =
      ds.map sumPolys := by
    unfold ds
    rw [List.map_map]
    apply List.map_congr_left
    intro color _
    exact schemeClusterSum_expansion s eta gamma axis color (s.incidences.zip selection)
  rw [he,product,observe_product_expansion]
  congr 1
  apply List.map_congr_left
  intro q _
  exact (ownedSum_observe cap axis q).symm

#print axioms schemeContract_observe
#print axioms observe_sumPolys
#print axioms observe_mul_sum
#print axioms observe_fold_mul
#print axioms expandProducts_choices
#print axioms observe_product_expansion
#print axioms schemeClusterSum_expansion
#print axioms schemeContract_cartesian

end GIR.Counting
