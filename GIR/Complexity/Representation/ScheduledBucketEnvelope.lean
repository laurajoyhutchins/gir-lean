import GIR.Complexity.Polynomial.ScheduledCoefficientMass
import GIR.Complexity.Asymptotics.CoefficientMassExponent

/-! Connect the qualified concrete scheduled preparation to the actual nested
signed-bucket fold. All exponents below are mathematical resource bounds,
not calls to log2 or exponentiation in the counting machine. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval

def scheduledTotals (a b g n : Nat) (f : GIR.CNF.Formula) : SignedTotals :=
  countSchemeTotals (preparedView (scheduledPrepared a b g n f)) (scheduledCap a b g n)

def scheduledContractionExponent (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  let s := preparedView (scheduledPrepared a b g n f)
  let E := s.incidences.length
  s.colors * (s.variables.length + (1+(4*universalK (4*b)+2)*E)*(s.predicates.length+E))

theorem scheduledTotals_value (a b g n : Nat) (f : GIR.CNF.Formula) :
    (scheduledTotals a b g n f).value =
      countWithScheme (preparedView (scheduledPrepared a b g n f)) (scheduledCap a b g n) :=
  countSchemeTotals_value _ _

theorem scheduledTotals_mass (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    totalMass (scheduledTotals a b g n f) ≤
      ((s.domains.map List.length).prod)^2 *
      maskLeafCount s.incidences.length (scheduledCap a b g n) * s.width *
      contractionMassBudget s (2^(4*universalK (4*b)+1)) := by
  apply countSchemeTotals_mass
  intro eta he gamma _ axis _ mask
  exact scheduled_contract_polynomial_mass a b g n f hg hv eta gamma he axis mask

theorem scheduled_contraction_exponent (a b g n : Nat) (f : GIR.CNF.Formula) :
    contractionMassBudget (preparedView (scheduledPrepared a b g n f))
      (2^(4*universalK (4*b)+1)) ≤ 2^(scheduledContractionExponent a b g n f) := by
  unfold contractionMassBudget scheduledContractionExponent
  exact contraction_mass_exponent _ _ _ _ (4*universalK (4*b)+1) _ (Nat.le_refl _)

/-- Sharper domain, mask and axis rates can be plugged in independently;
there is no additional decoder magnitude or coefficient-mass assumption. -/
theorem scheduledTotals_exponent_of_rates (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (d v w : Nat)
    (hD : ((preparedView (scheduledPrepared a b g n f)).domains.map List.length).prod ≤ 2^d)
    (hV : maskLeafCount (preparedView (scheduledPrepared a b g n f)).incidences.length
      (scheduledCap a b g n) ≤ 2^v)
    (hW : (preparedView (scheduledPrepared a b g n f)).width ≤ 2^w) :
    totalMass (scheduledTotals a b g n f) ≤
      2^(2*d+v+w+scheduledContractionExponent a b g n f) :=
  Nat.le_trans (scheduledTotals_mass a b g n f hg hv)
    (product_exponent _ _ _ _ d v w _ hD hV hW (scheduled_contraction_exponent a b g n f))

/-- A zero-safe upper exponent; evaluated only as a mathematical bound. -/
def upperExponent (x : Nat) : Nat := x.log2+1

theorem le_two_pow_upperExponent (x : Nat) : x ≤ 2^(upperExponent x) := by
  by_cases hx : x = 0
  · subst x; simp [upperExponent]
  · exact Nat.le_of_lt ((Nat.log2_lt hx).mp (Nat.lt_succ_self _))

def scheduledBucketExponent (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  let s := preparedView (scheduledPrepared a b g n f)
  2*upperExponent ((s.domains.map List.length).prod) +
    upperExponent (maskLeafCount s.incidences.length (scheduledCap a b g n)) +
    upperExponent s.width + scheduledContractionExponent a b g n f

/-- No abstract magnitude or rate premises: only scheduled input admission.
This bounds the *two buckets*, not the signed difference, for the actual
nested source fold. It does not assert runtime for their construction. -/
theorem scheduledTotals_exponent (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    totalMass (scheduledTotals a b g n f) ≤ 2^(scheduledBucketExponent a b g n f) := by
  unfold scheduledBucketExponent
  apply scheduledTotals_exponent_of_rates a b g n f hg hv
  all_goals exact le_two_pow_upperExponent _

theorem upperExponent_le_of_le_pow (x B : Nat) (h : x ≤ 2^B) :
    upperExponent x ≤ B+1 := by
  by_cases hx : x = 0
  · subst x; simp [upperExponent]
  · have hpos := Nat.two_pow_pos B
    have hlt : x < 2^(B+1) := by rw [Nat.pow_succ]; omega
    have hlog := (Nat.log2_lt hx).mpr hlt
    unfold upperExponent
    omega

/-- The zero-safe numerical binary widths of both actual buckets. This
is not a proof that the machine has already constructed canonical words. -/
theorem scheduledTotals_numeric_width (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let z := scheduledTotals a b g n f
    upperExponent z.positive + upperExponent z.negative ≤
      2*(scheduledBucketExponent a b g n f+1) := by
  have hm := scheduledTotals_exponent a b g n f hg hv
  unfold totalMass at hm
  have hp := upperExponent_le_of_le_pow (scheduledTotals a b g n f).positive
    (scheduledBucketExponent a b g n f) (by omega)
  have hq := upperExponent_le_of_le_pow (scheduledTotals a b g n f).negative
    (scheduledBucketExponent a b g n f) (by omega)
  omega

/-- Numeric finalizer allowance for the exact bucket values. A separate
machine theorem must identify its canonical operand lengths with these
numerical binary widths and supply the actual trace bound. -/
theorem scheduled_finalizer_allowance (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (T : Nat)
    (ht : T ≤ 117*(upperExponent (scheduledTotals a b g n f).positive+
      upperExponent (scheduledTotals a b g n f).negative)+6*n+144) :
    T ≤ 234*scheduledBucketExponent a b g n f+6*n+378 := by
  have hw := scheduledTotals_numeric_width a b g n f hg hv
  dsimp only at hw
  omega

example : upperExponent 0 = 1 := by decide
example : upperExponent 8 = 4 := by decide
example : upperExponent 7 = 3 := by decide

#print axioms scheduledTotals_value
#print axioms scheduledTotals_mass
#print axioms scheduled_contraction_exponent
#print axioms scheduledTotals_exponent_of_rates
#print axioms le_two_pow_upperExponent
#print axioms scheduledTotals_exponent
#print axioms upperExponent_le_of_le_pow
#print axioms scheduledTotals_numeric_width
#print axioms scheduled_finalizer_allowance
end GIR.Complexity
