import Lean

namespace GIR.Complexity.CoarseSimulation

/-- Uniform polynomial allowance for each measured macro invocation.
The extra one pays for guards even if the local allowance vanishes. -/
def localAllowance (C d X : Nat) : Nat := C*X^d+1

/-- A bound on the complete macro execution, including final halt.
All variables are resource counts, not the magnitudes of integer data. -/
theorem macro_cost_le (C d X V : Nat) (hX : 1 ≤ X) :
    V*localAllowance C d X+1 ≤ (C+2)*(X+V)^(d+1) := by
  let Z := X+V
  have hz : 0 < Z := by dsimp [Z]; omega
  have hxz : X ≤ Z := by dsimp [Z]; omega
  have hvz : V ≤ Z := by dsimp [Z]; omega
  have hp : 1 ≤ Z^d := Nat.one_le_pow _ _ hz
  have hlocal : localAllowance C d X ≤ (C+1)*Z^d := by
    unfold localAllowance
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hxz d)) hp
  have hprod : V*localAllowance C d X ≤ (C+1)*Z^(d+1) := by
    calc
      _ ≤ Z*((C+1)*Z^d) := Nat.mul_le_mul hvz hlocal
      _ = (C+1)*Z^(d+1) := by rw [Nat.pow_succ]; ac_rfl
  have h1 : 1 ≤ Z^(d+1) := Nat.one_le_pow _ _ hz
  change V*localAllowance C d X+1 ≤ (C+2)*Z^(d+1)
  rw [Nat.add_mul]
  have h2 : 1 ≤ 2*Z^(d+1) := by omega
  have hh := Nat.add_le_add hprod h1
  rw [Nat.add_mul,Nat.one_mul] at hh
  omega

/-- Fixed polynomial overhead preserves a common exponential majorant. -/
theorem polynomial_lift (K R A X p h d : Nat)
    (hr : R ≤ A*X^p*2^h) :
    K*R^d ≤ (K*A^d)*X^(p*d)*2^(h*d) := by
  calc
    _ ≤ K*(A*X^p*2^h)^d := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hr d)
    _ = _ := by rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]; ac_rfl

/-- Pair width, two operand supports and arithmetic cost remain distinct. -/
def productCharge (A P Q T : Nat) : Nat :=
  3+(6*A+(15+(20*A+(7*A+8+T)+21)*Q+2*A+3)+7)*P

theorem product_polynomial (M A P Q T C d : Nat)
    (ha : A ≤ M) (hp : P ≤ M) (hq : Q ≤ M)
    (hd : 1 ≤ d) (ht : T ≤ C*(M+1)^d) :
    productCharge A P Q T ≤ (C+92)*(M+1)^(d+2) := by
  let Z := M+1
  have hz : 0 < Z := by dsimp [Z]; omega
  have hZ : Z ≤ Z^d := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hz hd
  have hA : A ≤ Z^d := Nat.le_trans (show A ≤ Z by dsimp [Z]; omega) hZ
  have h1 : 1 ≤ Z^d := Nat.one_le_pow _ _ hz
  have hpair : 20*A+(7*A+8+T)+21 ≤ (C+56)*Z^d := by
    rw [Nat.add_mul C 56]
    change T ≤ C*Z^d at ht
    omega
  have hrow : (20*A+(7*A+8+T)+21)*Q ≤ (C+56)*Z^(d+1) := by
    calc
      _ ≤ ((C+56)*Z^d)*Z := Nat.mul_le_mul hpair (by dsimp [Z]; omega)
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]
  have hmono : Z^d ≤ Z^(d+1) := Nat.pow_le_pow_right hz (by omega)
  have hA' := Nat.le_trans hA hmono
  have h1' := Nat.le_trans h1 hmono
  have houter : 6*A+(15+(20*A+(7*A+8+T)+21)*Q+2*A+3)+7 ≤
      (C+89)*Z^(d+1) := by
    rw [Nat.add_mul C 56] at hrow
    rw [Nat.add_mul C 89]
    omega
  have hprod : (6*A+(15+(20*A+(7*A+8+T)+21)*Q+2*A+3)+7)*P ≤
      (C+89)*Z^(d+2) := by
    calc
      _ ≤ ((C+89)*Z^(d+1))*Z := Nat.mul_le_mul houter (by dsimp [Z]; omega)
      _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_succ]
  have hfinal : 1 ≤ Z^(d+2) := Nat.one_le_pow _ _ hz
  unfold productCharge
  change _ ≤ (C+92)*Z^(d+2)
  rw [Nat.add_mul C 89] at hprod
  rw [Nat.add_mul C 92]
  omega

/-- A row preserves its actual archive length and the number of right records. -/
def rowCharge (M A R T : Nat) : Nat :=
  8+7*(1+(2*M+2)*R)+(6*M+(7*A+8+T)+7)*R

theorem row_polynomial (M A R T C d : Nat)
    (ha : A ≤ M) (hr : R ≤ M) (hd : 1 ≤ d)
    (ht : T ≤ C*(M+1)^d) :
    rowCharge M A R T ≤ (C+64)*(M+1)^(d+1) := by
  let Z := M+1
  have hz : 0 < Z := by dsimp [Z]; omega
  have hM : M ≤ Z := by dsimp [Z]; omega
  have hR := Nat.le_trans hr hM
  have hA := Nat.le_trans ha hM
  have hZ : Z ≤ Z^d := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hz hd
  have hMd := Nat.le_trans hM hZ
  have hAd := Nat.le_trans hA hZ
  have h1 : 1 ≤ Z^d := Nat.one_le_pow _ _ hz
  have hp : 6*M+(7*A+8+T)+7 ≤ (C+28)*Z^d := by
    rw [Nat.add_mul C 28]
    change T ≤ C*Z^d at ht
    omega
  have hloop : (6*M+(7*A+8+T)+7)*R ≤ (C+28)*Z^(d+1) := by
    calc
      _ ≤ ((C+28)*Z^d)*Z := Nat.mul_le_mul hp hR
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]
  have htwo : Z^2 ≤ Z^(d+1) := Nat.pow_le_pow_right hz (by omega)
  have harc : (2*M+2)*R ≤ 2*Z^2 := by
    calc
      _ ≤ (2*Z)*Z := Nat.mul_le_mul (by dsimp [Z]; omega) hR
      _ = _ := by rw [Nat.pow_two,Nat.mul_assoc]
  have harc' := Nat.le_trans harc (Nat.mul_le_mul_left 2 htwo)
  have h1' : 1 ≤ Z^(d+1) := Nat.one_le_pow _ _ hz
  unfold rowCharge
  change _ ≤ (C+64)*Z^(d+1)
  rw [Nat.add_mul C 28] at hloop
  rw [Nat.add_mul C 64]
  omega

/-- Signed accumulation separates archive length from live term resources. -/
def signedCharge (A W L Q T : Nat) : Nat :=
  8*A+9+(29*W+36+(15+(20*L+(7*L+8+T)+21)*Q+2*L+3))

theorem signed_polynomial (X A W L Q T C d : Nat)
    (hw : W ≤ X) (hl : L ≤ X) (hq : Q ≤ X)
    (hd : 1 ≤ d) (ht : T ≤ C*(X+1)^d) :
    signedCharge A W L Q T ≤ 8*A+(C+150)*(X+1)^(d+1) := by
  let Z := X+1
  have hz : 0 < Z := by dsimp [Z]; omega
  have hX : X ≤ Z := by dsimp [Z]; omega
  have hQ := Nat.le_trans hq hX
  have hZ : Z ≤ Z^d := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hz hd
  have hL := Nat.le_trans (Nat.le_trans hl hX) hZ
  have hW := Nat.le_trans (Nat.le_trans hw hX) hZ
  have h1 : 1 ≤ Z^d := Nat.one_le_pow _ _ hz
  have hp : 20*L+(7*L+8+T)+21 ≤ (C+56)*Z^d := by
    rw [Nat.add_mul C 56]
    change T ≤ C*Z^d at ht
    omega
  have hloop : (20*L+(7*L+8+T)+21)*Q ≤ (C+56)*Z^(d+1) := by
    calc
      _ ≤ ((C+56)*Z^d)*Z := Nat.mul_le_mul hp hQ
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]
  have hm : Z^d ≤ Z^(d+1) := Nat.pow_le_pow_right hz (by omega)
  have hL' := Nat.le_trans hL hm
  have hW' := Nat.le_trans hW hm
  have h1' := Nat.le_trans h1 hm
  unfold signedCharge
  change _ ≤ 8*A+(C+150)*Z^(d+1)
  rw [Nat.add_mul C 56] at hloop
  rw [Nat.add_mul C 150]
  omega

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

#print axioms product_polynomial
#print axioms row_polynomial
#print axioms signed_polynomial
#print axioms ProductDimensions.cost_polynomial
#print axioms FactorDimensions.cost_le
#print axioms prefixBudget_append
#print axioms prefixBudget_le
#print axioms prefixBudget_mono
#print axioms factorList_cost_le
#print axioms macro_cost_le
#print axioms polynomial_lift
end GIR.Complexity.CoarseSimulation
