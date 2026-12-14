import GIRTests.PublicRoot
import GIRTests.Contract.Checks
import GIRTests.Contract.Counter
import GIRTests.ContractNumbering
import GIRTests.LabelCode
import GIRTests.NativeCounter
import GIRTests.NumberedWitness
import GIRTests.UniformResources
import GIRTests.AbstractScheme
import GIRTests.Geographic
import GIRTests.GenericCorrectness
import GIRTests.CNF
import GIRTests.Algebra

import GIRTests.Scheme

import GIRTests.Geography

import GIRTests.PolyTContractionCompiler
import GIRTests.PolyTDenseTraversal
import GIRTests.PolyTLeafReduction
import GIRTests.PolyTAssignmentCompiler
import GIRTests.PolyTPreparedResource
import GIRTests.PolyTWitness

/- Supplemental mathematical results retained for full verification, not
   re-exported through the public acceptance entry point. -/
import GIR.Counting.OwnershipQuotient
import GIR.Counting.FunctionalContract
import GIR.Counting.ZeroCapScalar
import GIRTests.PolyTWitnessMultiply
import GIRTests.PolyTWitnessDivide
import GIRTests.PolyTWitnessSigned
import GIRTests.DeferredFragment

-- Independent execution-injection certificate, maintained outside the public facade.
import GIR.Complexity.Composition.ExecutionFinalInjection

-- Conventional machine correspondence: downstream theorem, independently qualified.
import GIR.Complexity.Composition.BinaryTapeInterface

-- Experimental packed interpretation and resource certificates.
import GIRTests.PackedInteger
import GIRTests.PackedContraction
import GIRTests.PackedScatter
import GIRTests.PackedBlocks
import GIR.Complexity.Polynomial.PolyTRows

-- Canonical fixed-width ownership interpretation.
import GIR.Algebra.OwnershipProjection
import GIRTests.PackedSequentialChunks

import GIRTests.ChoiceAudit
