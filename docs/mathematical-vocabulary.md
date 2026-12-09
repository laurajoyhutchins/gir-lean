# Mathematical vocabulary

Use one name for each mathematical object and distinguish the specification, executable algorithm, structural cost, and machine implementation.

| Mathematical object | Lean vocabulary | Paper notation |
| --- | --- | --- |
| Finite Boolean formula | `GIR.CNF.Formula` | \\(\\varphi\\) |
| Assignment | `assignment` (local `x`) | \\(x\\) |
| Formula satisfaction | `GIR.CNF.satisfiesCNF` | \\(\\varphi(x)\\) |
| Reference model count | `GIR.CNF.modelCount` | \\(\\#\\mathrm{SAT}(\\varphi)\\) |
| Abstract executable retrieval scheme | `GIR.Scheme.Scheme` | \\(S\\) |
| Functional scheme contract | `GIR.Scheme.SchemeValid` | validity of \\(S\\) |
| Generic signed executable count | `countWithScheme` | scheme count |
| Primary / secondary advice | `eta` / `gamma` | \\(\\eta,\\gamma\\) |
| Coordinate | `axis` | \\(i\\) |
| Cluster label | `color` | \\(c\\) |
| Degree cutoff | `cap` | \\(\\kappa\\) |
| Exponent vector | `GIR.Algebra.Exponent` | \\(\\boldsymbol{\\alpha}\\) |
| First eligible coordinate | `GIR.Algebra.owner` | \\(\\operatorname{own}_{\\kappa}(\\boldsymbol{\\alpha})\\) |
| Coefficient equivalence | `GIR.Algebra.PolyEq` | equality of all coefficients |

The reference model count enumerates finite assignments and is not the fast algorithm.
The generic signed count is a distinct executable; its equality with the model count is
`countWithScheme_eq_modelCount`, under the existing scheme validity hypothesis.
The independent test oracle remains unchanged. Reserve a final uniform-count name for the
single computation to which both exactness and operational complexity are attached.

## Module ownership

- `Algebra.Polynomial`: sparse signed polynomial representation and executable arithmetic.
- `Algebra.CoefficientAlgebra`, `Algebra.Evaluation`, `Algebra.CoefficientOwner`, `Algebra.DegreeBounds`, `Algebra.OwnershipPartition`: coefficient equivalence, evaluation and generic ownership/degree laws.
- `CNF.Syntax`: finite formula and literal types.
- `CNF.Semantics`: satisfaction and exhaustive reference model count.
- `Scheme.Definition`: executable retrieval interface and marked decoder in `GIR.Scheme`.
- `Scheme.Validity`: mathematical contract in `GIR.Scheme`.
- `Scheme.AdviceDomain`: Cartesian advice enumeration facts.
- `Geography.Embedding`: deterministic incidence placement.
- `Geography.Prepared`: occupied retrieval data and advice operations.
- `Geography.PreparedView`: concrete-to-abstract scheme projection.
- `Geography.Certification`: scheduled scheme validity.
- `Counting.SchemeCounter`: generic executable.
- `Counting.AxisIndependentPolynomial`: common marked polynomial and recovery.
- `Counting.CoefficientSum`: finite owned-coefficient observation.
- `Counting.ModelCountEquality`: satisfaction and equality with finite model count.

The CNF namespace owns syntax and reference semantics. The remaining namespace migration,
consolidation of other reference definitions, and renaming of scheduled or sparsified algorithms
require independent coordinated work. No mathematical hypotheses have changed. In the complexity layer, distinguish
stored coefficient mass from absolute signed output, enumeration counts from structural
operation costs, and both from actual finite-machine bit costs. Do not collapse these
notions just because their bounds coincide.

Historical verification receipts refer to the original declaration spellings at their
recorded revisions. Renamed links describe the current source, not a new qualification.

## Executable counting entry points

All of these counters return an `Option Nat`, except the signed prepared counter; a refusal remains a refusal and is never replaced by a reference count.

- `GIR.Counting.countGeographicWithParameters`: explicitly parameterized geographic counting with admission checks.
- `GIR.Counting.countGeographicDirect`: direct small-instance branch.
- `GIR.Counting.countGeographicAdmitted`: admitted geographic branch.
- `GIR.Counting.countGeographicScheduled`: scheduled geographic counter.
- `GIR.SAT.Occurrence.countWithOccurrenceReductionParameters`: explicit-parameter occurrence reduction and geographic count.
- `GIR.SAT.Occurrence.countWithOccurrenceReduction`: scheduled occurrence reduction and geographic count.
- `GIR.SAT.Sparsification.countSparsificationLeaf`: raw terminal leaf count.
- `GIR.SAT.Sparsification.countCanonicalSparsificationLeaf`: canonical set-CNF leaf adapter.
- `GIR.SAT.Sparsification.countWithSparsification`: fixed-parameter sparsification plus leaf counting.

The independent reference oracle and the mathematical `GIR.CNF.modelCount` remain distinct from executable geographic counting. Reserve a uniform public counter for the proved uniform schedule.
