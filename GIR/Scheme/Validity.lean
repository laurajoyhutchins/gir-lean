import GIR.Scheme.Definition
import GIR.Algebra.Evaluation
import GIR.CNF.Syntax

open GIR.Algebra

/-! Candidate functional correctness contract for the generic engine.
These are explicit obligations, not axioms or a claim that the concrete
construction has discharged them. Cost bounds belong to a separate layer. -/
namespace GIR.Scheme
open GIR.RobustRetrieval

/-- Specification of the Cartesian advice domain. The engine streams it. -/
def adviceVectors : List (List Int) → List (List Int)
  | [] => [[]]
  | dom :: rest => dom.flatMap fun v => (adviceVectors rest).map (v :: ·)

def clusterAgree (s : Scheme I H) (axis color : Nat) (x y : Nat → Bool) : Prop :=
  ∀ j < s.variables.length, s.variables[j]![axis]! = color → x j = y j

def checksAll (s : Scheme I H) (eta gamma : H) (axis : Nat) (x : Nat → Bool) : Bool :=
  (List.range s.colors).all fun color => s.localChecks eta gamma axis color x

abbrev SchemeDimensions (s : Scheme I H) (n : Nat) (f : GIR.CNF.Formula) : Prop :=
  s.variables.length = n ∧ s.predicates.length = f.length

abbrev SchemeAddresses (s : Scheme I H) : Prop :=
  ∀ a ∈ s.variables ++ s.predicates,
  a.length = s.width ∧ ∀ c ∈ a, c < s.colors

abbrev SchemeEndpoints (s : Scheme I H) (n : Nat) (f : GIR.CNF.Formula) : Prop :=
  ∀ i ∈ s.incidences, (s.edge i).1 < f.length ∧ (s.edge i).2 < n

abbrev SchemeTermIndices (s : Scheme I H) (n : Nat) : Prop :=
  ∀ i ∈ s.incidences, ∀ t ∈ s.terms i, t.varId < n

abbrev SchemeMarkers (s : Scheme I H) : Prop :=
  ∀ i ∈ s.incidences, ∀ t ∈ s.terms i,
  t.degree.length = s.width ∧ ∀ axis < s.width,
    t.degree[axis]! = (if s.predicates[(s.edge i).1]![axis]! ==
      s.variables[t.varId]![axis]! then 0 else 1)

abbrev SchemeTwoLocal (s : Scheme I H) : Prop :=
  ∀ i ∈ s.incidences, ∀ t ∈ s.terms i, ∀ axis < s.width,
  s.variables[t.varId]![axis]! = s.predicates[(s.edge i).1]![axis]! ∨
  s.variables[t.varId]![axis]! = s.variables[(s.edge i).2]![axis]!

abbrev SchemeDegreeBudget (s : Scheme I H) (cap : Nat) : Prop :=
  (s.incidences.map fun i =>
  ((s.terms i).map fun t => t.degree.sum).foldl max 0).sum ≤ s.width * cap

abbrev SchemeExactDecode (s : Scheme I H) : Prop :=
  ∀ x : Nat → Bool, ∀ i ∈ s.incidences, ∀ axis < s.width,
  atOne (schemeLinearPart s (s.advice x) axis false i x) +
    atOne (schemeLinearPart s (s.advice x) axis true i x) =
    (if x (s.edge i).2 then 1 else 0)

/-- The geometric part of scheme correctness, independent of the
signed-incidence multiplicity and the advice-fibre obligations. -/
structure SchemeGeometryValid (s : Scheme I H) (n cap : Nat)
    (f : GIR.CNF.Formula) : Prop where
  width_pos : 0 < s.width
  colors_pos : 0 < s.colors
  dimensions : SchemeDimensions s n f
  addresses : SchemeAddresses s
  endpoints : SchemeEndpoints s n f
  termIndices : SchemeTermIndices s n
  markers : SchemeMarkers s
  twoLocal : SchemeTwoLocal s
  degreeBudget : SchemeDegreeBudget s cap
  exactDecode : SchemeExactDecode s

/-- The finite, coefficientwise mathematical obligations expected by the
counting argument. The fibre condition is expressed on enumerated flat
vectors so that duplicate encodings cannot silently multiply a count. -/
structure SchemeValid (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula) : Prop where
  width_pos : 0 < s.width
  colors_pos : 0 < s.colors
  dimensions : SchemeDimensions s n f
  addresses : SchemeAddresses s
  incidenceCoverage :
    (s.incidences.map fun i => ((s.edge i).1, (s.edge i).2, s.positive i)).Perm
      (f.zipIdx.flatMap fun (row,r) => row.map fun (j,b) => (r,j,b))
  endpoints : SchemeEndpoints s n f
  termIndices : SchemeTermIndices s n
  markers : SchemeMarkers s
  twoLocal : SchemeTwoLocal s
  degreeBudget : SchemeDegreeBudget s cap
  exactDecode : SchemeExactDecode s
  localCheckCongr : ∀ eta gamma axis color x y,
    axis < s.width → color < s.colors → clusterAgree s axis color x y →
    s.localChecks eta gamma axis color x = s.localChecks eta gamma axis color y
  adviceNodup : (adviceVectors s.domains).Nodup
  adviceUnique : ∀ x : Nat → Bool,
    ∃ eta ∈ adviceVectors s.domains, s.unpack eta = s.advice x ∧
      ∀ other ∈ adviceVectors s.domains, s.unpack other = s.advice x → other = eta
  splitExistsUnique : ∀ x : Nat → Bool, ∀ axis < s.width,
    ∀ eta ∈ adviceVectors s.domains, s.unpack eta = s.advice x →
      ∃ gamma ∈ adviceVectors s.domains,
        checksAll s (s.unpack eta) (s.unpack gamma) axis x = true ∧
        ∀ other ∈ adviceVectors s.domains,
          checksAll s (s.unpack eta) (s.unpack other) axis x = true → other = gamma
  splitSound : ∀ x : Nat → Bool, ∀ axis < s.width,
    ∀ eta ∈ adviceVectors s.domains, ∀ gamma ∈ adviceVectors s.domains,
      checksAll s (s.unpack eta) (s.unpack gamma) axis x = true →
        s.unpack eta = s.advice x

end GIR.Scheme
