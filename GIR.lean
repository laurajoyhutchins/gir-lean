/- Public proof root: exact counting, uniform mathematical resources and
   the actual typed executable. The generic compiler owns machine lowering.
   Legacy manually refined machines are not part of this proof root.
   The frozen V1 acceptance theorem is imported below. -/
import GIR.CNF.Semantics
import GIR.Geography.Certification
import GIR.Geography.SplitAdviceSoundness
import GIR.Geography.AdviceLocality
import GIR.Geography.SplitAdvice
import GIR.Counting.AdviceEnumeration
import GIR.Geography.AdviceEnumeration
import GIR.Scheme.Validity
import GIR.Counting.AdviceElimination
import GIR.Counting.GlobalMarkedExpansion
import GIR.Counting.Scheduled
import GIR.Results.BoundedOccurrence
import GIR.Results.ScheduledOccurrence
import GIR.Algebra.OwnershipPartition
import GIR.Counting.DegreeAccounting
import GIR.Counting.SelectionTruncation
import GIR.SAT.OccurrenceBounds
import GIR.SAT.OccurrenceMultiplicity
import GIR.Counting.ModelCountEquality
import GIR.Counting.AxisIndependentPolynomial
import GIR.Counting.OwnershipQuotient
import GIR.Counting.CoefficientSum
import GIR.Results.ExactLeaf
import GIR.Results.ExactSparsification
import GIR.Foundations.FiniteSearch
import GIR.Algebra.RepresentedSum
import GIR.Algebra.PolynomialMass
import GIR.Algebra.PolynomialSupport
import GIR.RobustRetrieval.Coefficient
import GIR.Counting.FunctionalContract
import GIR.Counting.ZeroCapScalar
import GIR.Counting.DenseContract
import GIR.RobustRetrieval.Constant

/- Uniform mathematical bounds. -/
import GIR.Complexity.Composition.UniformCount
import GIR.Complexity.Mathematical.UniformResourceEnvelope
import GIR.Complexity.Mathematical.PolyTScheduledProducts
import GIR.Complexity.Asymptotics.ScheduledDimensionBounds
import GIR.Complexity.Asymptotics.ScheduledVisitBounds

/- Typed executable and generic compiler certificates. -/
import GIR.Complexity.Composition.PolyTAssignmentCompiler
import GIR.Complexity.Composition.PolyTContractionAllocation
import GIR.Complexity.Composition.PolyTDenseTraversalResources
import GIR.Complexity.Composition.PolyTLeafCompiler
import GIR.Complexity.Composition.PolyTLeafResources
import GIR.Complexity.Composition.PolyTUniformHost
import GIR.Complexity.Composition.PolyTPreparedDimensions
import GIR.Complexity.Composition.PolyTScheduledResource
import GIR.Complexity.Composition.PolyTFinalTheorem
