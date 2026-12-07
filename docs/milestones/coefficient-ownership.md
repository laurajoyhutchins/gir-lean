# exhaustive coefficient ownership and truncation

Status: mathematical scope implemented and kernel-qualified at the prior combined revision; review remediation requires its own fresh combined qualification.

## Mathematical scope

Prove the first-low-coordinate partition for finite exponent vectors under the total degree budget. Establish existence, unique least qualifying coordinate, disjoint coefficient filters, and exact signed sum recovery. Show remote selections larger than the cutoff have no coefficient owned by that axis, using actual binary markers and degree propagation; prove no cancellation assumption. Own generic Algebra and the degree/truncation counting boundary. No dependency on the concrete retrieval construction.

## Acceptance gate

- Review the exact mathematical statement and dependency hypotheses before changing shared interfaces.
- Implement the named result on the actual executable definitions, preserving full multiplicities and signed arithmetic.
- All new declarations must pass pinned Lean kernel replay; record exact revision, commands and transitive axiom dependencies. No sorry, admit, unauthorized axioms, or weaker surrogate.
- Include focused independent regression or differential fixtures where useful; finite fixtures alone cannot close the milestone.
- Integrate narrower lemma PRs into this branch; merge the milestone only when its mathematical acceptance result and all declared dependencies are qualified.


## Qualified theorem inventory

| Requirement | Declarations (in `GIR.Counting`) |
| --- | --- |
| Inclusive owner and unique least index | `owner_exists`, `owner_some_spec`, `owner_unique_least` |
| Sparse support and degrees | `degreeWindow_mul`, `degreeWindow_product`, `schemeLinearPart_degreeWindow` |
| Exact occurrence accounting and degree budget | `schemeClausePart_degreeWindow`, `schemeClusterSum_degreeWindow`, `schemeValid_contract_degreeWindow` |
| Structural exclusion and streaming equality | `degreeWindow_filter_empty`, `schemeContract_highWeight_zero`, `schemeContract_foldMasks_full` |
| Signed partition and coefficientwise recovery | `owner_filters_disjoint`, `owner_filter_weighted_sum`, `degreeWindow_owner_observe_partition`, `schemeValid_contract_owner_partition`, `common_reference_owner_recovery` |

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
- `degreeWindow_sumPolys` preserves a shared window on the actual finite sum.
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
