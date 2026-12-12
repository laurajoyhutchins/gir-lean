# Canonical source closure pruning

Base: `1f4fbcb98d096774201298eaa4080e796a226bf4`. This stage removes disconnected GIR source modules, after the manual machine retirement at `4340c3ec6e189a0996700a6216ea76e05bfca289`.

Retained source roots:
- Every one of the 229 paths in the archived frozen acceptance source manifest, including its 169 GIR modules. Historical hash differences from the integrated revision are unchanged.
- The existing public GIR root, including manuscript declarations, its audit roots and the maintained mathematical verification profiles.
- The registered GIRTests root and its 15 active tests. All their local dependencies are retained.
- All compiler, contract, pinned vendor, manuscript and verification sources outside the GIR subtree remain unchanged by this deletion.

The retained public-root imports outside the historical GIR acceptance inventory were traversed to a fixed point using the source imports at `4340c3e`. Their 97 additional GIR modules remain. A new dependency check rejects missing archived acceptance modules and disconnected GIR or GIRTests sources. This is a conservative module-level pruning, not a declaration-level proof minimization.

The previous hosted job built the standalone public root and checked all manuscript declaration links, but the wider fresh replay failed on `OwnershipSignedEvents`, which refers to a retired `ownerKey` interface. That file is not needed by any retained root and is removed instead of repaired. No proof statement or axiom gate is weakened.

Deleted 64 disconnected GIR source modules:

- `GIR/Algebra/DegreeInterpretation.lean`
- `GIR/Algebra/DenseResources.lean`
- `GIR/Algebra/MassBitWidth.lean`
- `GIR/Algebra/OwnershipMass.lean`
- `GIR/Algebra/OwnershipMassEnvelope.lean`
- `GIR/Algebra/OwnershipSupport.lean`
- `GIR/Algebra/ReachableCharges.lean`
- `GIR/Algebra/ResourceInterpretation.lean`
- `GIR/Complexity/Asymptotics/CoarsePrefixArithmetic.lean`
- `GIR/Complexity/Asymptotics/CoarseProductArithmetic.lean`
- `GIR/Complexity/Asymptotics/CoarseRowArithmetic.lean`
- `GIR/Complexity/Asymptotics/CoarseSimulationArithmetic.lean`
- `GIR/Complexity/Asymptotics/DFSResourceArithmetic.lean`
- `GIR/Complexity/Asymptotics/GlobalRuntimeArithmetic.lean`
- `GIR/Complexity/Asymptotics/LeafBudgetArithmetic.lean`
- `GIR/Complexity/Asymptotics/PhysicalWordArithmetic.lean`
- `GIR/Complexity/Asymptotics/SignedClusterArithmetic.lean`
- `GIR/Complexity/Composition/GlobalRuntime.lean`
- `GIR/Complexity/Composition/MultiplicityBoundary.lean`
- `GIR/Complexity/Composition/VendoredOperationalContracts.lean`
- `GIR/Complexity/Geography/ConstructionVisits.lean`
- `GIR/Complexity/Geography/IncidencePartition.lean`
- `GIR/Complexity/Geography/PolyTAdviceTable.lean`
- `GIR/Complexity/Mathematical/BatchAppendArithmetic.lean`
- `GIR/Complexity/Mathematical/DenseMassBridge.lean`
- `GIR/Complexity/Mathematical/DenseProducerResources.lean`
- `GIR/Complexity/Mathematical/NestedExecutionArithmetic.lean`
- `GIR/Complexity/Mathematical/PhysicalServiceArithmetic.lean`
- `GIR/Complexity/Mathematical/ScheduledControllerResources.lean`
- `GIR/Complexity/Mathematical/ScheduledExecutionEnvelope.lean`
- `GIR/Complexity/Parameters/ParameterSelection.lean`
- `GIR/Complexity/Parameters/ParameterWord.lean`
- `GIR/Complexity/Parameters/PhysicalParameterWidths.lean`
- `GIR/Complexity/Parameters/PhysicalScheduleBank.lean`
- `GIR/Complexity/Parameters/ReusedSchedulePrefix.lean`
- `GIR/Complexity/Polynomial/CommonResourceReceipt.lean`
- `GIR/Complexity/Polynomial/InsertionCursor.lean`
- `GIR/Complexity/Polynomial/OwnershipComparisonReceipt.lean`
- `GIR/Complexity/Polynomial/OwnershipEncoding.lean`
- `GIR/Complexity/Polynomial/OwnershipResourceReceipt.lean`
- `GIR/Complexity/Polynomial/OwnershipSignedEvents.lean`
- `GIR/Complexity/Polynomial/PolyTLinearPart.lean`
- `GIR/Complexity/Polynomial/PrefixPolynomialStorage.lean`
- `GIR/Complexity/Representation/AddressMismatchSpec.lean`
- `GIR/Complexity/Representation/BucketPrefixes.lean`
- `GIR/Complexity/Representation/FinalizationBudget.lean`
- `GIR/Complexity/Representation/FlatExponentKey.lean`
- `GIR/Complexity/Representation/MultiplicityWord.lean`
- `GIR/Complexity/Representation/OwnerRecords.lean`
- `GIR/Complexity/Representation/PolyTBatchConsumer.lean`
- `GIR/Complexity/Representation/PolyTScheduledConsumer.lean`
- `GIR/Complexity/Representation/ProducerFramingBudget.lean`
- `GIR/Complexity/Representation/SignedArithmetic.lean`
- `GIR/Complexity/Representation/SmallDivisor.lean`
- `GIR/Complexity/Representation/StorageAccounting.lean`
- `GIR/Complexity/Representation/TermRecords.lean`
- `GIR/Counting/DegreeInterpretation.lean`
- `GIR/Counting/MassBitWidth.lean`
- `GIR/Counting/OwnershipMassEnvelope.lean`
- `GIR/Counting/OwnershipSupport.lean`
- `GIR/Counting/ResourceInterpretation.lean`
- `GIR/Counting/StaticMassWidth.lean`
- `GIR/Counting/StaticMassWidthBounds.lean`
- `GIR/Results/DirectSpecialization.lean`

The exact resulting tree still requires successful hosted build, manuscript link verification and independent fresh replay before merging. Historical source is recoverable from the parent commit.
