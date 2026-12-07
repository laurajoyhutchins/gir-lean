import Lake
open Lake DSL

package gir

@[default_target]
lean_lib GIR where
  srcDir := "GIR"
  roots := #[`GIR, `QueryStreamFixedBlocks, `GirRobustRetrieval, `GirRobustRetrievalTable, `GirRobustRetrievalPacket, `GirBinomial, `GirAdviceBound, `GirEmbedding, `GirLinear, `GirGeographicCount, `GirContraction, `GirPlacementBalance, `GirIncidenceBalance, `GirPlacementAdmission, `GirPreparedSupport, `GirOccupiedLookup, `GirIndexedBlocks, `GirPreparedRetrieval, `GirSmallInstance, `GirAdviceContract, `GirOccupiedCodec, `GirUnifiedScheme, `GirSchemeCorrespondence, `GirCoefficientAlgebra, `GirClusterExpansion, `GirLocalAssignments, `GirConcreteLocality, `GirReduction]
