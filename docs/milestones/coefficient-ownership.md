# exhaustive coefficient ownership and truncation

Status: mathematical scope and semantic-name review remediation implemented. The review child passed kernel and blueprint checks; exact integrated-head qualification remains required.

## Mathematical scope

Prove the first-low-coordinate partition for finite exponent vectors under the total degree budget. Establish existence, unique least qualifying coordinate, disjoint coefficient filters, and exact signed sum recovery. Show remote selections larger than the cutoff have no coefficient owned by that axis, using actual binary markers and degree propagation; prove no cancellation assumption. Own generic Algebra and the degree/truncation counting boundary. No dependency on the concrete retrieval construction.

## Acceptance gate

- Review the exact mathematical statement and dependency hypotheses before changing shared interfaces.
- Implement the named result on the actual executable definitions, preserving full multiplicities and signed arithmetic.
- All new declarations must pass pinned Lean kernel replay; record exact revision, commands and transitive axiom dependencies. No sorry, admit, unauthorized axioms, or weaker surrogate.
- Include focused independent regression or differential fixtures where useful; finite fixtures alone cannot close the milestone.
- Integrate narrower lemma PRs into this branch; merge the milestone only when its mathematical acceptance result and all declared dependencies are qualified.


## Qualified theorem inventory

| Requirement | Declarations (in `GIR.Algebra` or `GIR.Counting`, according to mathematical ownership) |
| --- | --- |
| Inclusive owner and unique least index | `owner_exists_of_totalDegree_le`, `owner_eq_some_implies_firstEligible`, `owner_exists_leastEligible_of_totalDegree_le` |
| Sparse support and degrees | `degreeBounds_mul`, `degreeBounds_product_map`, `schemeLinearPart_degreeBounds` |
| Exact occurrence accounting and degree budget | `schemeClausePart_degreeBounds`, `schemeClusterSum_degreeBounds`, `schemeContractProduct_degreeBounds_of_valid` |
| Structural exclusion and streaming equality | `ownerFilter_eq_nil_of_axisDegree_gt_cap`, `schemeContract_eq_zero_of_weight_gt_cap`, `foldMasks_schemeContract_eq_fullSum` |
| Signed partition and coefficientwise recovery | `owner_filters_disjoint`, `sum_ownerFilters_eq_weightedSum`, `sum_ownerFilterObservations_eq_observe_of_admissibleSupport`, `schemeContractProduct_ownerPartition_of_valid`, `sum_ownedSum_eq_atOne_of_admissibleSupport` |

All five child PRs (#15, #22, #26, #29, #30) were integrated. The
[combined qualification run 47891035120](https://github.com/laurajoyhutchins/gir-lean/actions/runs/47891035120)
passed against merge candidate `704c09ce4b804609b063548e6301f9b2513b96f2`
(milestone `a748fe1dafee416ff5a2b919b6f4fc001d925f8d`, main
`b0b9bbbf00ebc9326af9218949745054b382b4ab`). Lean 4.34.1, compiler commit
`5045d0056413266e57c625dcd7c365b10e377c52`. The job replayed 62
modules, produced 532 printed axiom reports (all subsets of
`propext`, `Classical.choice`, `Quot.sound`), and qualified 15 existing blueprint links.

## Review remediation

- Public `import GIR` exposes the terminal ownership and truncation theorems.
- `degreeBounds_sumPolys` preserves a shared window on the actual finite sum.
  The conditional fold lemma is shared by cluster summation; the sum operation
  is relocated unchanged to the algebra layer.
- `GIR.FiniteSums.sum_partition` unifies the natural and signed occurrence
  accounting. No runtime changes or concrete retrieval imports.
- The repeated-incidence regression has an explicit `SchemeValid` witness and
  instantiates the universal vanishing and streaming theorems.
- `scripts/check.sh` now imports every replayed module and audits repository
  declarations in the Lean environment with `Lean.collectAxioms`, rather than
  relying exclusively on printed reports. Run `lake build` and
  `bash scripts/check.sh` on the exact candidate; the combined main run must
  also pass the blueprint checker. Retain the CI receipt for that new revision.

The qualification above applies to the prior revision, not automatically to
review remediation. Common-reference recovery remains conditional on
coefficient equivalence, which belongs to the separate cluster-factorization
milestone. No claim of scheme construction, full exact counting, or ETH.

## Semantic names and module boundaries

Canonical names follow [the shared proof conventions](../proof-conventions.md).
`CoefficientOwner` characterizes the executable first eligible axis;
`DegreeBounds` states total-degree upper and chosen-axis lower bounds on stored
exponents; `OwnershipPartition` includes coefficient-equivalent recovery.
`DegreeAccounting` combines incidence, clause, cluster and valid-contraction
bounds. `SelectionTruncation` and `MaskEnumeration` retain independent
roles. Legacy import-only modules and declaration aliases are removed; consumers
must import the canonical modules and use the canonical declarations directly. The earlier CI receipt predates this
refactor; the new candidate must be qualified independently. The original review did not migrate shared namespaces, change runtime operators, or strengthen proof hypotheses. Subsequent semantic refactors place algebra declarations in `GIR.Algebra`; the historical receipt below retains its original meaning.

## Integrated review receipt

The semantic-name review child #56 passed kernel run [47898246994](https://github.com/laurajoyhutchins/gir-lean/actions/runs/47898246994) and blueprint run [47898247000](https://github.com/laurajoyhutchins/gir-lean/actions/runs/47898247000) at `c6c4386d9c2029ccbe35e270c6c42d20fd98f505`. Its merge commit `1b60628c75dc0eae7c1547c6d35cd04412ced021` and the replay-request commit `f9380817616fe66ed7ed268f23f1caf796eb9c25` have the identical Git tree `f9c88cae1243502d5456fa63cb896b9ce5624774`. This receipt documents source identity, not a new CI execution.
