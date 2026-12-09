import GIR.Complexity.Mathematical.ParameterizedCostExtensions

/-! Multivariate numerical accounting. The dimensions describe admitted live
resources, not final output size. A caller must still certify the dimensions
and the supplied pair allowance against the actual machine execution. -/
namespace GIR.Complexity.Mathematical.ParameterizedCost

structure PairDimensions where
  coordinateBits : Nat
  coordinates : Nat
  operandBits : Nat
  accumulatorBits : Nat
  recordBits : Nat
  keyBits : Nat
  accumulatorTerms : Nat

/-- The source framing formula of TermProductPreparation.inputWidth. -/
def PairDimensions.inputWidth (v : PairDimensions) : Nat :=
  2*(v.operandBits+1)+3+(2*(v.coordinateBits+1)+2)*v.coordinates

structure ProductDimensions where
  pair : PairDimensions
  leftTerms : Nat
  rightTerms : Nat

/-- Keep the two operand supports and the live accumulator support separate.
The pair callback excludes the replay charge 7*A+8. -/
def ProductDimensions.cost (v : ProductDimensions) (pairCost : PairDimensions → Nat) : Nat :=
  productCharge v.pair.inputWidth v.leftTerms v.rightTerms (pairCost v.pair)

theorem ProductDimensions.cost_polynomial (v : ProductDimensions)
    (pairCost : PairDimensions → Nat) (M C d : Nat)
    (hA : v.pair.inputWidth ≤ M) (hP : v.leftTerms ≤ M) (hQ : v.rightTerms ≤ M)
    (hd : 1 ≤ d) (ht : pairCost v.pair ≤ C*(M+1)^d) :
    v.cost pairCost ≤ (C+92)*(M+1)^(d+2) :=
  product_polynomial M _ _ _ _ C d hA hP hQ hd ht

structure FactorDimensions where
  oldArchive : Nat
  leftArchive : Nat
  rightArchive : Nat
  product : ProductDimensions

/-- Includes product handoff (2 old + 3 right + 6 left + 14),
compiled return (+1), and the record iterator (6 right + 7).
The iterator's three initial/final transitions are charged once per list. -/
def FactorDimensions.cost (v : FactorDimensions) (pairCost : PairDimensions → Nat) : Nat :=
  2*v.oldArchive+6*v.leftArchive+9*v.rightArchive+22+v.product.cost pairCost

theorem FactorDimensions.cost_le (v : FactorDimensions) (pairCost : PairDimensions → Nat)
    (A T : Nat) (ho : v.oldArchive ≤ A) (hl : v.leftArchive ≤ A)
    (hr : v.rightArchive ≤ A) (ht : v.product.cost pairCost ≤ T) :
    v.cost pairCost ≤ 17*A+22+T := by
  unfold FactorDimensions.cost
  omega

/-- Each charge uses the actual preceding accumulator; repeated equal items
need not have equal costs. No runtime instruction is added by this fold. -/
def prefixBudget {S X : Type} (step : S → X → S) (charge : S → X → Nat) :
    S → List X → Nat
  | _, [] => 0
  | s, x::xs => charge s x + prefixBudget step charge (step s x) xs

theorem prefixBudget_append {S X : Type} (step : S → X → S) (charge : S → X → Nat)
    (s : S) (xs ys : List X) :
    prefixBudget step charge s (xs++ys) =
      prefixBudget step charge s xs + prefixBudget step charge (xs.foldl step s) ys := by
  induction xs generalizing s with
  | nil => simp [prefixBudget]
  | cons x xs ih =>
    simp only [List.cons_append, List.foldl_cons, prefixBudget, ih, Nat.add_assoc]

theorem prefixBudget_le {S X : Type} (step : S → X → S) (charge : S → X → Nat)
    (s : S) (xs : List X) (T : Nat)
    (h : ∀ pre x rest, xs = pre++x::rest → charge (pre.foldl step s) x ≤ T) :
    prefixBudget step charge s xs ≤ T*xs.length := by
  induction xs generalizing s with
  | nil => simp [prefixBudget]
  | cons x xs ih =>
    have hx : charge s x ≤ T := h [] x xs rfl
    have ht := ih (step s x) (fun pre y rest he =>
      h (x::pre) y rest (congrArg (List.cons x) he))
    simp only [prefixBudget, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem prefixBudget_mono {S X : Type} (step : S → X → S)
    (charge charge' : S → X → Nat) (s : S) (xs : List X)
    (h : ∀ pre x rest, xs = pre++x::rest →
      charge (pre.foldl step s) x ≤ charge' (pre.foldl step s) x) :
    prefixBudget step charge s xs ≤ prefixBudget step charge' s xs := by
  induction xs generalizing s with
  | nil => simp [prefixBudget]
  | cons x xs ih =>
    have hx := h [] x xs rfl
    have ht := ih (step s x) (fun pre y rest he =>
      h (x::pre) y rest (congrArg (List.cons x) he))
    exact Nat.add_le_add hx ht

/-- Preserve the old uniform factor-list majorant as a specialization. -/
theorem factorList_cost_le {S X : Type} (step : S → X → S)
    (dimensions : S → X → FactorDimensions) (pairCost : PairDimensions → Nat)
    (s : S) (xs : List X) (A T : Nat)
    (h : ∀ pre x rest, xs = pre++x::rest →
      let v := dimensions (pre.foldl step s) x
      v.oldArchive ≤ A ∧ v.leftArchive ≤ A ∧ v.rightArchive ≤ A ∧
        v.product.cost pairCost ≤ T) :
    3+prefixBudget step (fun a x => (dimensions a x).cost pairCost) s xs ≤
      3+(17*A+22+T)*xs.length := by
  apply Nat.add_le_add_left
  apply prefixBudget_le
  intro pre x rest hs
  obtain ⟨ho,hl,hr,ht⟩ := h pre x rest hs
  exact FactorDimensions.cost_le _ _ A T ho hl hr ht

#print axioms ProductDimensions.cost_polynomial
#print axioms FactorDimensions.cost_le
#print axioms prefixBudget_append
#print axioms prefixBudget_le
#print axioms prefixBudget_mono
#print axioms factorList_cost_le
end GIR.Complexity.Mathematical.ParameterizedCost
