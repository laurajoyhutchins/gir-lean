import GIRTests.PublicRoot
import GIRTests.AbstractScheme
import GIRTests.Geographic
import GIRTests.GenericCorrectness
import GIRTests.Sparsification
import GIRTests.CNF
import GIRTests.Algebra

import GIRTests.Scheme

import GIRTests.Geography

import GIRTests.CountingInterface
import GIRTests.ExactLeaf
import GIRTests.PolyTContractionCompiler
import GIRTests.PolyTDenseTraversal
import GIRTests.PolyTLeafReduction
import GIRTests.PolyTAssignmentCompiler
import GIRTests.PolyTPreparedResource
import GIRTests.PolyTWitness

/- Supplemental mathematical results retained for full verification, not
   re-exported through the public acceptance entry point. UniformCount
   transitively covers the scheduled and exact sparsification results. -/
import GIR.Counting.OwnershipQuotient
import GIR.Foundations.FiniteSearch
import GIR.Algebra.RepresentedSum
import GIR.Algebra.PolynomialMass
import GIR.Algebra.PolynomialSupport
import GIR.Counting.FunctionalContract
import GIR.Counting.ZeroCapScalar
import GIR.Complexity.Composition.UniformCount
import GIR.Complexity.Mathematical.UniformResourceEnvelope
import GIR.Complexity.Mathematical.PolyTScheduledProducts
import GIR.Complexity.Asymptotics.ScheduledDimensionBounds
import GIR.Complexity.Asymptotics.ScheduledVisitBounds
