# Reference producer accounting retirement

Candidate based on #279 at `c16f7cdca241dd69d0548ab6d7648a2b0646aaaa`, after the historical fuel-DFS
retirement and minimal public root. The declaration audit of #271 (run
[48896734207](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48896734207),
[artifact 16580493088](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48896734207/artifacts/16580493088))
identified 4,690 acceptance-reachable repository declarations out of 10,125,
and 129 modules with no acceptance-reachable declarations. In particular,
the historical resource allowance, sparse polynomial producer, and
scheduled product prefix certificate were outside the acceptance closure.
#280 separately qualified their consolidation (run 48900167992); further
maintaining this secondary certificate is unnecessary for the final theorem.

This candidate removes 61 non-frozen GIR.Complexity modules and the
reference factor-descriptor module, 62 Lean modules total. It preserves every
path in the frozen acceptance manifest, all canonical typed/PolyT execution,
the constructive compiler-witness work, and all surviving test modules.
The four verification-only imports are removed, the older audit roots are
adjusted, and the offline resource profile points to the actual typed
producer certificate. No frozen source, vendor source, acceptance theorem,
proof premise, parameter schedule, or executable is changed.

Selection is conservative at the frozen-file boundary: the six modified
frozen GIR sources on the parent were inspected for imports; surviving
test and supplemental non-frozen GIR roots were also inspected. Existing
static dependency checking and full source replay must still validate all
remaining imports, blueprint declarations, axioms and test roots. Not a
deletion oracle based solely on declaration reachability. No merge until
parent qualification and this candidate's focused/full verification succeed.

## Retired files

- `GIR/Complexity/Asymptotics/CoefficientMassExponent.lean`
- `GIR/Complexity/Asymptotics/ScheduledDimensionBounds.lean`
- `GIR/Complexity/Asymptotics/ScheduledVisitBounds.lean`
- `GIR/Complexity/Asymptotics/UniformBatchRate.lean`
- `GIR/Complexity/Composition/CoarseStreamEnvelope.lean`
- `GIR/Complexity/Composition/UniformTerminalDensity.lean`
- `GIR/Complexity/Enumeration/BatchTraversal.lean`
- `GIR/Complexity/Enumeration/EnumerationPrefixes.lean`
- `GIR/Complexity/Enumeration/NestedVisits.lean`
- `GIR/Complexity/Enumeration/TraversalProjection.lean`
- `GIR/Complexity/Geography/CoefficientWork.lean`
- `GIR/Complexity/Geography/EnumeratedAdviceBounds.lean`
- `GIR/Complexity/Geography/PlacementScans.lean`
- `GIR/Complexity/Geography/PreparationStructuralCost.lean`
- `GIR/Complexity/Geography/PreparedCoefficientWork.lean`
- `GIR/Complexity/Geography/PreparedIncidenceSizes.lean`
- `GIR/Complexity/Geography/RetrievalCoefficientBounds.lean`
- `GIR/Complexity/Mathematical/EnumerationEnvelope.lean`
- `GIR/Complexity/Mathematical/PolyTScheduledProducts.lean`
- `GIR/Complexity/Mathematical/PowerEnvelope.lean`
- `GIR/Complexity/Mathematical/ProducerResources.lean`
- `GIR/Complexity/Mathematical/Section46.lean`
- `GIR/Complexity/Mathematical/UniformCount.lean`
- `GIR/Complexity/Mathematical/UniformResourceArithmetic.lean`
- `GIR/Complexity/Mathematical/UniformResourceEnvelope.lean`
- `GIR/Complexity/Parameters/AdviceBudget.lean`
- `GIR/Complexity/Parameters/ScheduledBudgets.lean`
- `GIR/Complexity/Parameters/ScheduledIncidenceBounds.lean`
- `GIR/Complexity/Parameters/ScheduledSupport.lean`
- `GIR/Complexity/Polynomial/AccumulatorPrefixBounds.lean`
- `GIR/Complexity/Polynomial/ClauseStructuralCost.lean`
- `GIR/Complexity/Polynomial/ClusterCoefficientMass.lean`
- `GIR/Complexity/Polynomial/ClusterFactorBudgets.lean`
- `GIR/Complexity/Polynomial/ClusterStructuralCost.lean`
- `GIR/Complexity/Polynomial/ConcreteMagnitude.lean`
- `GIR/Complexity/Polynomial/ContractionBounds.lean`
- `GIR/Complexity/Polynomial/ContractionCoefficientMass.lean`
- `GIR/Complexity/Polynomial/FactorCheckStructuralCost.lean`
- `GIR/Complexity/Polynomial/OperationReceiptCore.lean`
- `GIR/Complexity/Polynomial/OuterMagnitude.lean`
- `GIR/Complexity/Polynomial/PolyTBoundedProduct.lean`
- `GIR/Complexity/Polynomial/PolyTMultiplication.lean`
- `GIR/Complexity/Polynomial/PolyTPolynomial.lean`
- `GIR/Complexity/Polynomial/PolynomialOperations.lean`
- `GIR/Complexity/Polynomial/PolynomialSupportBounds.lean`
- `GIR/Complexity/Polynomial/PreparedClusterProduction.lean`
- `GIR/Complexity/Polynomial/PreparedContractProduction.lean`
- `GIR/Complexity/Polynomial/PreparedFactorBounds.lean`
- `GIR/Complexity/Polynomial/ProductAccounting.lean`
- `GIR/Complexity/Polynomial/ProductStructuralCost.lean`
- `GIR/Complexity/Polynomial/ScheduledClusterEnvelope.lean`
- `GIR/Complexity/Polynomial/ScheduledClusterProduction.lean`
- `GIR/Complexity/Polynomial/ScheduledCoefficientMass.lean`
- `GIR/Complexity/Representation/BatchCoefficientMassBounds.lean`
- `GIR/Complexity/Representation/ContractionBatch.lean`
- `GIR/Complexity/Representation/NestedCoefficientMassBounds.lean`
- `GIR/Complexity/Representation/NestedSignedTotals.lean`
- `GIR/Complexity/Representation/PreparedBatchProduction.lean`
- `GIR/Complexity/Representation/ScheduledBatchMass.lean`
- `GIR/Complexity/Representation/ScheduledBucketEnvelope.lean`
- `GIR/Complexity/Representation/SchemeBatches.lean`
- `GIR/Counting/FactorDescriptors.lean`

The earlier source and proof history remains available in Git, including
the qualified alternative #280. Historical evidence manifests are not
rewritten. The #277 cross-package audit should use canonical roots and
retain its archived six-root results as historical evidence, not require
retired declarations on current main.
