# Reuse of original research

Historical source revision: 446b4bdc36340eea298111b1ce37e304cf19ae95 (MIT). This is provenance only; no build or proof depends on the historical repository. Upstream OAI proofs stay vendored unchanged.

## Native ports in this change

| Historical declaration(s) | Native destination | Scope |
|---|---|---|
| QueryStreamFiniteCursor: scan, scan_append, scan_spec, run, run_succ, run_bound, run_complete, run_sound | GIR.Foundations.FiniteCursor | Full port, exact first accepted rank and predicate-call count |
| QueryStreamCodeSearch: firstRun, firstRun_sound, firstRun_complete, cursor_eq_firstRun, searchMeteredRun, searchMeteredRun_bound, searchRun, searchMeteredRun_eq, searchRun_complete | GIR.Foundations.FiniteSearch | Generic ranked search only; not the old Cayley/ternary candidate code |
| QueryStreamOuterTotality: terminalRun, terminalRun_sound, terminalRun_complete, rootFuel, countAutoRun, countAutoRun_sound, countAutoRun_complete, countSATWith, countSATWith_correct | GIR.Sparsification.Totality | Full port, exact count conditional on the nontrivial terminal service; conservative potential is not a sharp time bound |
| QueryStreamConstructiveSignatures: codeSum, codeSum_decode, codeSum_ofFn_decode | GIR.Algebra | Extract generic represented sum and decoding, no signature tuple dependency |
| QueryStreamConstructiveLeaf: productRun, productRun_correct | GIR.Complexity.ProductAccounting | Adapt historical receipt pattern to the actual GIR left fold; projection and uniform per-call cost composition; not a bit-cost theorem |

Each port's exact source blob is recorded in vendor/SOURCES.json. The new combined build and axiom audit must pass before qualification.

## Theorem-level screening

The historical robust retrieval five modules and FixedBlocks have already been migrated (declaration-name coverage; theorem equivalence must be checked separately when needed). ConstructiveDFS is already native in GIR.Sparsification.Traversal.

- ConstructiveLeaf (blob e29755a00ef470edde3fa8a0cf564fc4743247c1): convolution_correct, readCode_correct, truncProgram and sourceProductRun_correct concern univariate truncated quotient-ring arrays. GIR operates on multivariate sparse signed integer lists. Do not import their large proof closure or identify their costs with GIR's actual runtime. Reuse the represented-operation induction pattern, and prove intermediate support and coefficient mass directly for insertTerm/add/mul/product.
- ConstructiveSignatures: source_subtree_sum, runTotal_eq_eventTotal, runTotal_callbackWeight and codedTupleRun_decode involve first-occurrence signature representatives. GIR enumerates Cartesian advice domains and bounded masks; the actual advice fold already has foldChoices_exact. The generic sum extraction is reusable; callback-count arguments must be adapted to those actual traversals.
- SignedIntegration: producedPairRun_correct, producedSignedRun_correct use original Taylor-array decoding and ternary difference pairs, not GIR's marker exponents or first-low-coordinate ownership. Reuse the decode-then-contract proof architecture, not those algorithm-specific statements as GIR theorems.
- ConstructivePairs: weightedSum_eq_pairFamily, visits_eq_pairCount and codedPairRun_correct concern DifferencePairs.fold; the binary foldMasks requires its own recurrence and exact binomial bound.
- HighScheduling: prefixRun_eq is a generic optional rank sum; highRun_eq/fullRun_correct depend on the old high-coordinate schedule. GIR does not use that decomposition. A port is justified only at an actual ranked call site.
- IntegerCoordinates, ConstructiveRing, ConstructivePacking, ConstructiveRecovery: ternary modular ring, interpolation and reconstruction are not used by GIR's exact Int polynomials. Keep their historical results intact; do not reintroduce the old numerical representation as an extra dependency.
- ConstructivePreparation: normalizeRun_eval is already covered by the recovered exact normalization; queryRun_ambient and queryRun_clauseCount are analogous to the existing GIR raw bridge. Its field and Hermite preparation do not apply to GIR.

## Next proof edges

Connect actual raw leaf to the native traversal via a reachable-width-three representation contract. Prove exact callback count for foldMasks and foldChoices; derive bit-event costs from actual operations. Prove a signed coefficient-mass invariant for every partial accumulator of insertTerm/add/mul, then obtain per-operation bounds for productFoldRun. The extracted generic finite search and sum proofs are available but are not claimed to be used by the current geographic algorithm until a call-site refinement is proved.

## Sparse signed polynomial adaptation

The historical product receipt and represented-arithmetic induction are now adapted to the actual GIR sparse signed list in GIR/Algebra/PolynomialMass.lean and GIR/Algebra/PolynomialSupport.lean. The first bounds L1 mass through insert, add, neg, scalar, every multiplication row and outer fold, and the factor fold; individual stored coefficients are bounded by that mass. The second maintains unique physical keys and a predicate on stored keys, including equal width and componentwise exponent limits, and converts any finite containing universe into a physical length bound. These are candidate Lean declarations until the combined kernel run passes. The bounded-key universe is defined via Fin u → Fin (D+1); candidate cardinality and physical support bounds are included. The signed ownership sum is bounded by coefficient mass and the actual schemeContract by the product of cluster masses in GIR/Complexity/ContractionBounds.lean. Prefix resource bounds tied to actual factor budgets and signed bit-operation accounting remain to be proved. Neither this adaptation nor the earlier generic callback receipts constitute a finite-machine time theorem.

### Concrete decoder and cluster magnitude

GIR/Complexity/ClusterMass.lean now targets the actual linear fold, clause polynomial and cluster assignment fold. For a decoder mass bound L, a row with r selected incidences costs at most 1+(1+L)^r in coefficient mass, regardless of remote bits or polarity. For v local variables and a bound B on each actual accepted product, cluster mass is at most 2^v B. GIR/Complexity/RetrievalMagnitude.lean derives the concrete coefficient bound 2^maskLength from the signed fold and gives a decoder mass bound 2^maskLength*(B+T), where B bounds every entry of the actual advice row and T is the actual nonzero term count. These are candidate Lean declarations pending qualification; B must still be bounded over all enumerated advice, and T and maskLength by the prepared block. Clause/cluster factors must be charged with their actual incidence partition (not multiplied by all colors as if each had the full graph). Degree bounds and bit-operation correspondence remain separate.

The focused workflow checks the algebra/counting modules without rebuilding the sparsification closure. It does not replace the full combined-head kernel check.

## 2026-12-07 follow-up: theorem-level recovery audit

Re-read all seven historical modules at the exact original revision, rather than relying on their names. The following are not additional unproved dependencies.

| Historical source and declarations | Disposition |
|---|---|
| ConstructivePreparation: normalizeRun_eval, queryRun_ambient, queryRun_clauseCount, prepareRun_precision/field/hermite/addressed_order | Normalization and ambient preservation already covered; remaining preparation is old ternary field/Hermite construction, not GIR place/prepare. |
| FiniteCursor: scan_spec, run_bound, run_complete, run_sound | Full existing native port; no missing cursor theorem. Do not substitute a rank search for the actual recursive folds. |
| OuterTotality: terminalRun_complete, countAutoRun_complete, countSATWith_correct | Existing native port and reachable-width extension; exact sparsification now on main. Coarse rootFuel does not bound runtime. |
| ConstructiveLeaf: productRun_correct, factorProductRun_correct, sourceProductRun_length_le | Generic product pattern already adapted and qualified in ProductReceipts. Remaining statements depend on dense truncation/quotient-ring arrays, not physical sparse GIR lists. |
| SignedIntegration: producedPairRun_correct, producedSignedRun_correct | Numerical equality for the old attained-tuple and ternary pair traversals; not a signed magnitude invariant. ConcreteMagnitude is the native replacement. |
| IntegerCoordinates: residue_bound, reconstruct, unique_coordinates | Modular residue coordinate facts; GIR uses exact signed integers and cannot inherit these magnitude bounds. |
| HighScheduling: prefixRun_eq, fullRun_correct, optionalMarkRun_correct | Optional rank-sum proof pattern only; actual high-coordinate schedule absent from GIR. |
| ConstructivePairs: weightedSum_eq_pairFamily, visits_eq_pairCount; ConstructiveSignatures: runTotal_callbackWeight, codeSum_decode | Adapt callback-weight projection to actual GIR foldChoices/foldMasks in NestedReceipt. Preserve the result and charge the real contraction receipt in the same accumulator. No old ternary pair family, oracle, or signature table imported. |

The new nested receipt is a candidate until focused qualification. Its weighted bound applies to the supplied contraction charges, not all execution time. The outstanding obligations are concrete contraction cost, composition of clause and local-check receipts, outer node and representation charges, intermediate machine magnitudes, and native arithmetic/bit-machine refinement. Reuse the already vendored SparseBudgetProgram, DFSNative, BinaryArithmetic and EncodingBounds at those call sites; none is a substitute for GIR's full operational proof.
