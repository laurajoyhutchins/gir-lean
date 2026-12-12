# Complexity module ownership

Baseline: PR #8 head `1913d53389cb8c50bfcf4288574647fdbac1c48c`. This is a source-layout refactor, not a new complexity result. Apart from the explicitly removed duplicate definitions and renamed scale theorem, public Lean declaration names in `GIR.Complexity` remain unchanged; module paths convey mathematical responsibility, not a new namespace or a claim of a strict dependency DAG.

## Resource vocabulary

| Resource | Interpretation |
| --- | --- |
| Stored coefficient mass | Sum of absolute values of stored signed coefficients, including duplicates; bounds each coefficient and signed observation but is not their signed sum. |
| Enumeration count | Number of actual visits or callbacks, not the bit cost of the callback. |
| Structural cost | Explicit source-level operation count (existing receipt pairs); excludes payload arithmetic/encoding unless measured explicitly. |
| Representation volume | Record counts, encoded bits or storage bounds, with the unit stated. |
| Machine cost | Cost of the actual encoded state transition trace under its proved refinement. |
| Uniform growth | Asymptotic envelopes and parameter bounds; not a proof that an executable realizes them. |

The canonical stored coefficient mass is `coefficientMass` in `GIR/Algebra/PolynomialMass.lean`. Its equality with the sum of absolute stored entries is `coefficientMass_eq_sum_natAbs`. The canonical scale is `scheduleScale` in `Parameters/Scale.lean`; both executable parameter selection and asymptotic analysis import this dependency-free module. The duplicate definitions `physicalMass` and `growthScale` have been removed. This consolidation requires exact-head kernel replay and downstream adoption. The producer-to-stream-to-machine bridge must not be inferred from the directory names.

## Complete path migration

All names below are relative to `GIR/Complexity/`, with the `.lean` suffix omitted.

| Previous module | Canonical module |
| --- | --- |
| UniformGrowth | Asymptotics/UniformGrowth |
| PhysicalMassExponent | Asymptotics/CoefficientMassExponent |
| BatchVolumeArithmetic | Asymptotics/BatchVolumeArithmetic |
| UniformParameters | Parameters/UniformParameters |
| ScheduledBudgets | Parameters/ScheduledBudgets |
| ScheduledIncidenceBounds | Parameters/ScheduledIncidenceBounds |
| ScheduledSupport | Parameters/ScheduledSupport |
| AdviceBudget | Parameters/AdviceBudget |
| EnumerationAccounting | Enumeration/EnumerationAccounting |
| EnumerationPrefixes | Enumeration/EnumerationPrefixes |
| MaskBound | Enumeration/MaskBound |
| NestedVisits | Enumeration/NestedVisits |
| BatchTraversal | Enumeration/BatchTraversal |
| TraversalProjection | Enumeration/TraversalProjection |
| IncidencePartition | Geography/IncidencePartition |
| ConstructionVisits | Geography/ConstructionVisits |
| PlacementScans | Geography/PlacementScans |
| PrepareReceipt | Geography/PreparationStructuralCost |
| PreparedIncidenceSizes | Geography/PreparedIncidenceSizes |
| DecoderAdviceCore | Geography/EnumeratedAdviceBounds |
| RetrievalMagnitudeCore | Geography/RetrievalCoefficientBounds |
| DegreeAccountingCore | Polynomial/PolynomialSupportBounds |
| ContractionBounds | Polynomial/ContractionBounds |
| ClusterMassCore | Polynomial/ClusterCoefficientMass |
| AccumulatorMagnitudeCore | Polynomial/ContractionCoefficientMass |
| AccumulatorMagnitude | Polynomial/AccumulatorPrefixBounds |
| ConcreteMagnitude | Polynomial/ConcreteMagnitude |
| OuterMagnitude | Polynomial/OuterMagnitude |
| ScheduledPhysicalMass | Polynomial/ScheduledCoefficientMass |
| ClusterFactorBudgets | Polynomial/ClusterFactorBudgets |
| PolynomialOperations | Polynomial/PolynomialOperations |
| ProductAccounting | Polynomial/ProductAccounting |
| ProductReceipts | Polynomial/ProductStructuralCost |
| ClusterReceipts | Polynomial/ClusterStructuralCost |
| InsertionCursor | Polynomial/InsertionCursor |
| StorageAccounting | Representation/StorageAccounting |
| TermRecords | Representation/TermRecords |
| OwnerRecords | Representation/OwnerRecords |
| BatchRecordModel | Representation/BatchRecordModel |
| SchemeBatches | Representation/SchemeBatches |
| BatchVolume | Representation/BatchVolume |
| ScheduledBatchVolume | Representation/ScheduledBatchVolume |
| BatchMassEnvelope | Representation/BatchCoefficientMassBounds |
| ScheduledBatchMass | Representation/ScheduledBatchMass |
| ScheduledBucketEnvelope | Representation/ScheduledBucketEnvelope |
| BucketPrefixes | Representation/BucketPrefixes |
| NestedMassEnvelope | Representation/NestedCoefficientMassBounds |
| NestedSignedTotals | Representation/NestedSignedTotals |
| SignedTotals | Representation/SignedTotals |
| OwnerScan | Representation/OwnerScan |
| OwnedScanFold | Representation/OwnedScanFold |
| SignedArithmetic | Representation/SignedArithmetic |
| FinalizationBudget | Representation/FinalizationBudget |
| SignedRefinement | Machine/SignedRefinement |
| GeographicAccumulator | Machine/GeographicAccumulator |
| AccumulatorExecution | Machine/AccumulatorExecution |
| FinalizerPorts | Machine/FinalizerPorts |
| OwnerCursorMachine | Machine/OwnerCursorMachine |
| TermFoldBridge | Machine/TermFoldBridge |
| TermIteration | Machine/TermIteration |
| TermHeaderMachine | Machine/TermHeaderMachine |
| TermContributionMachine | Machine/TermContributionMachine |
| TermMachine | Machine/TermMachine |
| PolynomialMachine | Machine/PolynomialMachine |
| ContractionBatch | Machine/ContractionBatch |
| ContractionStream | Machine/ContractionStream |
| ScheduledStreamInput | Machine/ScheduledStreamInput |
| ScheduledStreamExecution | Machine/ScheduledStreamExecution |
| CountOutputMachine | Machine/CountOutputMachine |
| CountOutputTape | Machine/CountOutputTape |
| Operational | Composition/VendoredOperationalContracts |

## Removed compatibility modules

- ClusterMass: import Polynomial/ClusterCoefficientMass, RobustRetrievalPacket and Mathlib.Tactic directly.
- DegreeAccounting: import Polynomial/PolynomialSupportBounds, Algebra/PolynomialSupport and Mathlib.Tactic directly.
- RetrievalMagnitude: import Geography/RetrievalCoefficientBounds and the expanded ClusterMass dependencies directly.

The focused workflow discovers every complexity module recursively; branch-specific target names are migrated. Historical proof receipts are tied to their original revisions. Active child PRs must migrate their import paths before merging this change. No claims of new kernel qualification or end-to-end bit complexity are made here.

## Producer additions on PR #8

Source: `2f278cb534771971a022c851b589b6439aadfe6f`. Declaration names are preserved; only import paths change.

| Previous module | Canonical module |
| --- | --- |
| FactorCheckReceipts | Polynomial/FactorCheckStructuralCost |
| InsertionKeyMachine | Machine/InsertionKeyMachine |
| ProducerFrameMachine | Machine/ProducerFrameMachine |
| ProducerFramingBudget | Representation/ProducerFramingBudget |

| ScheduledCountOutput | Machine/ScheduledCountOutput |

Combined architecture snapshot: #124 `e7eb089fd6fa6932a70d91eb046016fbbdc4e1d4`, #129 `3cc519413c1705d2342bc6984e7110b69977deb6`, #8 `a22509d72165f1574d1af584616069a3b4a855ae`. Mathematical declarations retain their canonical functional namespaces. Source migration is not a qualification receipt.

## Subsequent #8 development

Source: `f039648406850b1e2e4c6a33deeafb416090e445`. Preserve declaration namespaces and the actual new proof work while migrating the imports.

| Previous module | Canonical module |
| --- | --- |
| MultiplicityBoundary | Composition/MultiplicityBoundary |
| MultiplicityCompiled | Machine/MultiplicityCompiled |
| MultiplicityMachine | Machine/MultiplicityMachine |
| MultiplicityWord | Representation/MultiplicityWord |
| UniformBatchRate | Asymptotics/UniformBatchRate |
| UniformTerminalDensity | Composition/UniformTerminalDensity |
| UnusedHeaderBoundary | Composition/UnusedHeaderBoundary |
| UnusedHeaderMachine | Machine/UnusedHeaderMachine |

## Reconciliation with the later #8 development

Source: `6f5cb601c0b0053b066e6497cd21b26c26647e56`. Preserve the coefficient optimization, structural construction receipts, measured DFS, and completion-ledger tooling. The following additional paths retain declaration namespaces:

| Previous module | Canonical module |
| --- | --- |
| ClauseReceipts | Polynomial/ClauseStructuralCost |
| CoefficientWork | Geography/CoefficientWork |
| DFSResourceArithmetic | Asymptotics/DFSResourceArithmetic |
| PreparedBatchProduction | Representation/PreparedBatchProduction |
| PreparedClusterProduction | Polynomial/PreparedClusterProduction |
| PreparedCoefficientWork | Geography/PreparedCoefficientWork |
| PreparedContractProduction | Polynomial/PreparedContractProduction |
| PreparedFactorBounds | Polynomial/PreparedFactorBounds |
| ScheduledClusterEnvelope | Polynomial/ScheduledClusterEnvelope |
| ScheduledClusterProduction | Polynomial/ScheduledClusterProduction |
| ScheduledDFS | Machine/ScheduledDFS |

Combined qualification required. Historical source receipts remain tied to original revisions.
