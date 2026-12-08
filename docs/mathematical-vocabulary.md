# Mathematical vocabulary

Use one name for each mathematical object and distinguish the specification, executable algorithm, structural cost, and machine implementation.

| Mathematical object | Lean vocabulary | Paper notation |
| --- | --- | --- |
| Finite Boolean formula | `Formula` | \\(\\varphi\\) |
| Assignment | `assignment` (local `x`) | \\(x\\) |
| Formula satisfaction | `satisfiesCNF` | \\(\\varphi(x)\\) |
| Reference model count | `modelCount` | \\(\\#\\mathrm{SAT}(\\varphi)\\) |
| Abstract executable retrieval scheme | `Scheme` | \\(S\\) |
| Functional scheme contract | `SchemeValid` | validity of \\(S\\) |
| Generic signed executable count | `countWithScheme` | scheme count |
| Primary / secondary advice | `eta` / `gamma` | \\(\\eta,\\gamma\\) |
| Coordinate | `axis` | \\(i\\) |
| Cluster label | `color` | \\(c\\) |
| Degree cutoff | `cap` | \\(\\kappa\\) |
| Exponent vector | `Exponent` | \\(\\boldsymbol{\\alpha}\\) |
| First eligible coordinate | `owner` | \\(\\operatorname{own}_{\\kappa}(\\boldsymbol{\\alpha})\\) |
| Coefficient equivalence | `PolyEq` | equality of all coefficients |

The reference model count enumerates finite assignments and is not the fast algorithm.
The generic signed count is a distinct executable; its equality with the model count is
`countWithScheme_eq_modelCount`, under the existing scheme validity hypothesis.
The independent test oracle remains unchanged. Reserve a final uniform-count name for the
single computation to which both exactness and operational complexity are attached.

## Module ownership

- `Scheme.Definition`: executable interface and its operations.
- `Scheme.Validity`: mathematical contract.
- `Counting.SchemeCounter`: generic executable.
- `Counting.AxisIndependentPolynomial`: common marked polynomial and recovery.
- `Counting.CoefficientSum`: finite owned-coefficient observation.
- `Counting.ModelCountEquality`: satisfaction and equality with finite model count.

This first naming change does not move namespaces, consolidate reference definitions,
rename the scheduled or sparsified algorithms, or alter any mathematical hypotheses.
Those changes require independent coordinated work. In the complexity layer, distinguish
stored coefficient mass from absolute signed output, enumeration counts from structural
operation costs, and both from actual finite-machine bit costs. Do not collapse these
notions just because their bounds coincide.

Historical verification receipts refer to the original declaration spellings at their
recorded revisions. Renamed links describe the current source, not a new qualification.
