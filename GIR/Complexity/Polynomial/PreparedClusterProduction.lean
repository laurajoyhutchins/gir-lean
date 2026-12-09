import GIR.Complexity.Polynomial.ClauseStructuralCost

/-! Compose the concrete decoder/check receipts with the existing cluster
product and addition receipts. These are structural source charges, not
finite-machine time. In particular assignment lookup, list/index payload
operations, coefficient arithmetic and serialization are separate obligations. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

/-- Retain the exact factor order and do not discard zero factors. -/
def preparedFactorReceipts (p : Prepared) (eta : Hints) (axis color : Nat)
    (selected : List (Incidence × Bool)) (x : Nat → Bool) :
    List (Poly × Nat) :=
  let s := preparedView p
  let rows := (List.range s.predicates.length).filter fun i =>
    (s.predicates[i]!)[axis]! == color
  let remotes := selected.filter fun (i,b) => b &&
    (s.variables[(s.edge i).2]!)[axis]! == color
  rows.map (fun i => preparedClauseReceipt p eta axis i selected x) ++
    remotes.map (fun z => preparedLinearReceipt p eta axis true z.1 x)

theorem preparedFactorReceipts_value (p : Prepared) (eta : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool)) (x : Nat → Bool) :
    (preparedFactorReceipts p eta axis color selected x).map Prod.fst =
      clusterFactors (preparedView p) eta axis color selected x := by
  simp [preparedFactorReceipts, clusterFactors, List.map_map, Function.comp_def,
    preparedClauseReceipt_value, preparedLinearReceipt_value]

/-- New receipt evaluates the checks for every assignment, even when rejected.
The accepted branch uses the actual factor receipts before multiplying. -/
def preparedClusterStepReceipt (p : Prepared) (eta gamma : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool))
    (acc : Poly) (bits : Mask) : Poly × Nat :=
  let s := preparedView p
  let x := clusterAssignment s axis color bits
  let chk := localChecksReceipt p eta gamma axis color x
  if chk.1 then
    let fs := preparedFactorReceipts p eta axis color selected x
    let prod := physicalProductReceipt s.width (fs.map Prod.fst)
    let a := addReceipt acc prod.1
    (a.1, prod.2+a.2+1+chk.2+(fs.map Prod.snd).sum)
  else (acc,1+chk.2)

/-- Additional charge over the earlier product/add-only receipt.
This is an accounting expression, not a second runtime pass. -/
def preparedClusterExtra (p : Prepared) (eta gamma : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool)) (bits : Mask) : Nat :=
  let x := clusterAssignment (preparedView p) axis color bits
  let chk := localChecksReceipt p eta gamma axis color x
  chk.2 + if chk.1 then
    ((preparedFactorReceipts p eta axis color selected x).map Prod.snd).sum
  else 0

theorem preparedClusterStepReceipt_value (p : Prepared) (eta gamma : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool))
    (acc : Poly) (bits : Mask) :
    (preparedClusterStepReceipt p eta gamma axis color selected acc bits).1 =
      (clusterStepReceipt (preparedView p) eta gamma axis color selected acc bits).1 := by
  have hc : (localChecksReceipt p eta gamma axis color
      (clusterAssignment (preparedView p) axis color bits)).1 =
      (preparedView p).localChecks eta gamma axis color
        (clusterAssignment (preparedView p) axis color bits) :=
    localChecksReceipt_value p eta gamma axis color _
  cases h : (preparedView p).localChecks eta gamma axis color
      (clusterAssignment (preparedView p) axis color bits) <;>
    simp [preparedClusterStepReceipt, clusterStepReceipt, hc, h,
      preparedFactorReceipts_value] <;> rfl

theorem preparedClusterStepReceipt_charge (p : Prepared) (eta gamma : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool))
    (acc : Poly) (bits : Mask) :
    (preparedClusterStepReceipt p eta gamma axis color selected acc bits).2 =
      (clusterStepReceipt (preparedView p) eta gamma axis color selected acc bits).2 +
      preparedClusterExtra p eta gamma axis color selected bits := by
  have hc : (localChecksReceipt p eta gamma axis color
      (clusterAssignment (preparedView p) axis color bits)).1 =
      (preparedView p).localChecks eta gamma axis color
        (clusterAssignment (preparedView p) axis color bits) :=
    localChecksReceipt_value p eta gamma axis color _
  by_cases h : (preparedView p).localChecks eta gamma axis color
      (clusterAssignment (preparedView p) axis color bits) = true
  · simp only [preparedClusterStepReceipt, clusterStepReceipt, preparedClusterExtra,
      hc, h, if_true, preparedFactorReceipts_value]
    omega
  · simp only [preparedClusterStepReceipt, clusterStepReceipt, preparedClusterExtra,
      hc, h, if_false, Nat.add_zero, Bool.false_eq_true] <;> omega

/-- Transport the added charge through exactly the same fold and states. -/
private theorem fold_extra (step old : C → A → C × Nat) (extra : A → Nat)
    (hv : ∀ a x, (step a x).1 = (old a x).1)
    (hc : ∀ a x, (step a x).2 = (old a x).2 + extra x)
    (a : C) (xs : List A) :
    (foldReceipt step a xs).2 =
      (foldReceipt old a xs).2 + (xs.map extra).sum := by
  induction xs generalizing a with
  | nil => simp [foldReceipt]
  | cons x xs ih =>
    simp only [foldReceipt, hv, hc, ih, List.map_cons, List.sum_cons]
    omega

def preparedClusterPolynomialReceipt (p : Prepared) (eta gamma : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool)) : Poly × Nat :=
  let w := wordsReceipt (clusterVariableCount (preparedView p) axis color)
  let a := foldReceipt (preparedClusterStepReceipt p eta gamma axis color selected) [] w.1
  (a.1,w.2+a.2)

theorem preparedClusterPolynomialReceipt_value (p : Prepared) (eta gamma : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool)) :
    (preparedClusterPolynomialReceipt p eta gamma axis color selected).1 =
      schemeClusterSum (preparedView p) eta gamma axis color selected := by
  rw [← clusterPolynomialReceipt_value]
  simp only [preparedClusterPolynomialReceipt, clusterPolynomialReceipt]
  rw [foldReceipt_value _ _ (preparedClusterStepReceipt_value p eta gamma axis color selected),
      foldReceipt_value _ _ (fun _ _ => rfl)]

theorem preparedClusterPolynomialReceipt_charge (p : Prepared) (eta gamma : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool)) :
    (preparedClusterPolynomialReceipt p eta gamma axis color selected).2 =
      (clusterPolynomialReceipt (preparedView p) eta gamma axis color selected).2 +
      ((words (clusterVariableCount (preparedView p) axis color)).map
        (preparedClusterExtra p eta gamma axis color selected)).sum := by
  simp only [preparedClusterPolynomialReceipt, clusterPolynomialReceipt, wordsReceipt_value]
  rw [fold_extra _ _ _ (preparedClusterStepReceipt_value p eta gamma axis color selected)
    (preparedClusterStepReceipt_charge p eta gamma axis color selected)]
  omega

private theorem sum_charge_le (xs : List A) (f : A → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ B*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- Use a uniform bound on the emitted factor receipts. The check charge
is discharged by the concrete prepared-block theorem, including rejected
assignments. The factor bound is the next construction obligation. -/
theorem preparedClusterExtra_le (p : Prepared) (eta gamma : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool)) (bits : Mask)
    (F : Nat)
    (hF : ((preparedFactorReceipts p eta axis color selected
      (clusterAssignment (preparedView p) axis color bits)).map Prod.snd).sum ≤ F) :
    preparedClusterExtra p eta gamma axis color selected bits ≤
      2*p.keys.length*(p.blocks.map List.length).sum+p.blocks.length+F := by
  have hc := localChecksReceipt_cost p eta gamma axis color
    (clusterAssignment (preparedView p) axis color bits)
  unfold preparedClusterExtra
  dsimp only
  split <;> omega

/-- Compose with the previous cluster support bound without counting the
assignments twice. No bound on a rejected assignment's accepted branch
is needed for the more general hypothesis stated here. -/
theorem preparedClusterPolynomialReceipt_cost_additive (p : Prepared)
    (eta gamma : Hints) (axis color : Nat) (selected : List (Incidence × Bool))
    (B : Nat)
    (h : ∀ bits ∈ words (clusterVariableCount (preparedView p) axis color),
      preparedClusterExtra p eta gamma axis color selected bits ≤ B) :
    (preparedClusterPolynomialReceipt p eta gamma axis color selected).2 ≤
      (clusterPolynomialReceipt (preparedView p) eta gamma axis color selected).2 +
      B*2^(clusterVariableCount (preparedView p) axis color) := by
  rw [preparedClusterPolynomialReceipt_charge]
  apply Nat.add_le_add_left
  have hs := sum_charge_le _ _ B h
  rwa [words_length] at hs

#print axioms preparedClusterExtra_le
#print axioms preparedClusterPolynomialReceipt_cost_additive

#print axioms preparedFactorReceipts_value
#print axioms preparedClusterStepReceipt_value
#print axioms preparedClusterStepReceipt_charge
#print axioms preparedClusterPolynomialReceipt_value
#print axioms preparedClusterPolynomialReceipt_charge
end GIR.Complexity
