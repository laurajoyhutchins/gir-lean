# PolyT consumer cutover and retirement plan

Audit basis: GIR revision c201f7b00d18e455261604f31c9c9db89a0e30bf.
This is a replacement plan, not a claim that the old executable proof
has already been superseded.

## Dependency chain that must remain valid until cutover

ScheduledCountOutput -> ScheduledStreamExecution -> ContractionStream ->
ContractionBatch -> PolynomialMachine -> TermMachine ->
OwnerCursorMachine -> TermContributionMachine -> GeographicAccumulator.

CountOutputTape -> CountOutputMachine -> PolynomialMachine is the
other branch into ScheduledCountOutput.

TermHeaderMachine is also used by TermMachine and CountOutputMachine.
AccumulatorCanonical and AccumulatorExecution depend on the physical
GeographicAccumulator separately. The physical implementations may
remain relevant to the older OAI backend until its consumers migrate.

## Replacement map

| Old physical proof | Semantic replacement | Outstanding before removal |
| --- | --- | --- |
| OwnerCursorMachine | PolyTOwnedFold.ownerScan_poly; OwnerScan.ownerScan_beq | Kernel-check certificate; migrate callers |
| TermContributionMachine | PolyTOwnedFold.callback_poly; PolyTSignedTotals.addInt_poly | Kernel-check callback; migrate callers |
| GeographicAccumulator, AccumulatorCanonical, AccumulatorExecution | SignedTotals; PolyTSignedTotals.addInt_poly | Preserve all live callers until replacement route is accepted |
| TermMachine, PolynomialMachine | PolyTOwnedFold.ownedScanFold_poly / ownedTotals_poly | Kernel-check fold; actual producer delivers typed terms; same run/resource contract |
| ContractionBatch, ContractionStream | bounded fold of typed batches and owned coefficient folds | certify actual batch traversal and input production, prefix encoded size, and resource bounds |
| CountOutputMachine, CountOutputTape | natural subtraction certificate and generic typed-output host | nonnegativity; correct multiplicity; exact output encoding; host kernel check |
| ScheduledStreamExecution, ScheduledCountOutput | full typed consumer, connected to the actual producer and fixed host | verify end-to-end exactness and finite-machine cost on actual input |

The two-bucket signed accumulator is different from signed polynomial
addition. Do not remove SignedAccumulationRuntime,
MeasuredPolynomialAccumulation, SignedUnitRecord, or the polynomial
multiplication and retrieval modules merely because the consumer fold
has been certified. They implement other operations. Preserve the
mathematical mass, ownership and degree lemmas.

## Required cutover acceptance

1. Build the imported PolyT library, owned coefficient fold and generic
   exact-result host with Lean 4.34.1; audit their axioms.
2. Certify the actual batch callback and batch iteration using the same
   typed list/iterator operations, with encoded-prefix bounds. Keep
   producer and consumer on one executable representation; no assumption
   of a preloaded stream in the ultimate theorem.
3. Certify natural output from the existing two nonnegative totals,
   explicitly preserving the nonnegativity premise and the unused-variable
   multiplicity. Use the existing signed_difference and restored_signed
   lemmas, not new binary arithmetic code.
4. Connect the actual producer, raw input preparation and uniform
   schedule. Prove one fixed finite machine has the existing exact count
   and the claimed resource envelope. The new host outputs a finite
   symbol word of some Nat; establish the required external output
   encoding/refinement explicitly if the final statement requires bits.
5. Switch the canonical acceptance theorem, imports and focused checks
   to the new route. Audit remaining reverse dependencies and delete
   only the old physical-only declarations with no remaining live
   obligation; retain reusable mathematical specifications.
6. Full kernel qualification and axiom audit at the milestone. Keep
   the old route available until that gate passes, not as a permanent
   parallel implementation or compatibility shim.

## Current evidence

Run 48478540466 built the generalized size host, terminal-state adapter,
and actual signed accumulator certificate. It did not check the exact
output host because its Lake root was absent; this was corrected in
747ab3e6c66e0b0abe2c0d6ce91f9d58b3a32a59. The latest ownership fold
candidate is c201f7b. At this audit, focused run 48557213363 was in
progress. No old machine modules have been removed.

## Typed consumer candidate

PolyTBatchConsumer adds an outer bounded fold over axis/poly pairs,
reusing the certified owned-fold candidate for each actual batch.
The accumulator growth is bounded by a quadratic in the encoded batch
length, and the natural finalizer uses existing subtraction and the
explicit global nonnegativity theorem. The value theorem describes
all batches, not a prefiltered contribution list. Mapping the actual
scheduled producer to this typed interface and proving its generation
cost remain outstanding. The new module is included in focused checks;
no physical modules removed. Previous run 48557213363 failed on host
and ownership proof elaboration, addressed in deff9254; the original
signed scalar fold compiled. Neither this patch nor the repairs are
qualified yet.

## Actual scheduled-batch connection (candidate)

PolyTScheduledConsumer projects each existing scheduled batch to its
axis and exact typed polynomial. typed_makeBatch reuses makeBatch_terms;
consume_batches_value reuses the typed fold's algebraic theorem.
The scheduled value and natural count theorems use scheduled_batches_value,
scheduledTotals_value and the existing geographic correctness theorem,
without importing ScheduledCountOutput or its machine dependencies.
This is functional transport: scheduledInput still includes construction
of the entire batch collection and the termWords conversion. No claim is
made that count_poly certifies scheduledInput or raw-CNF generation.
A certified typed producer and uniform encoded-size/transition envelope
remain required. Focused qualification pending, including fixes for
representation elaboration in run 48558255858.

## First producer algebra certificates (candidate)

PolyTPolynomial proves that the original sparse insertion is a first-match
prefix/suffix split plus a constant number of typed operations, including
zero cancellation and repeated input keys. Imported takeWhile, dropWhile,
listCases, append and signed arithmetic give a candidate PolyT certificate.
The existing polynomial addition is then a bounded fold, with encoded
length growth charged per input term. Negation is a certified map.
No physical insertion modules or new polynomial representations are added.
This covers the sparse producer's original operations; it is not a claim
that the separately developed dense quotient is already compiled.
Multiplication, variable-length products, retrieval, enumeration and raw
input preparation still need the actual executable resource certificates.
Focused verification remains pending.

## Pairwise polynomial multiplication (candidate)

PolyTMultiplication constructs exactly the Cartesian pair terms in the
original nested fold order, then reuses the addition certificate. The
indexed exponent zip runs over min of the operand list lengths (unary
witness from the actual list), not a binary-magnitude range. This is a
local polynomial-time certificate in encoded operand length; arbitrary
products still require the existing GIR prefix size/degree/mass bounds.
The pair list is a polynomial-size intermediate, not a new canonical
representation. Its cost is charged by PolyT, rather than hidden in
host evaluation. Qualification is pending. Run 48559958719 verified
PolyTOwnedFold; host map transport, batch arithmetic and insertion
elaboration fixes were applied on the concurrently synchronized base.

## Bounded products (candidate)

PolyTBoundedProduct bridges the existing product support and absolute
coefficient mass theorems to the imported tree-word encoding. It charges
binary coordinate width, coefficient bit width, list framing, and actual
support for every factor prefix. product_poly_of_envelope applies the
existing PolyT.foldl closure with an explicit polynomial bound in local
encoded input length. It deliberately does not claim that arbitrary
variable-length products are polynomial-time or that the original CNF
length alone bounds all intermediate polynomials. Scheduled producer
instantiation must discharge the factor generation and prefix envelope
premises using the existing uniform resource bounds. Qualification pending.

## Scheduled product prefixes (candidate)

PolyTScheduledProducts instantiates the generic prefix bound for both
actual scheduled inner cluster factors and outer color factors. It uses
producer_dimensions, scheduled_inner_factors and scheduled_outer_factors.
The same cubic prefixBudget M bounds encoded storage on both paths; M
is the existing producerDimension. Its polynomial closure is explicit.
This is a value-size bridge, not an execution theorem: factor production,
initialization and the measured transition schedule remain to be certified.
Run 48561606497 built GIRHostResult and PolyTBatchConsumer. Remaining
insertion, shared algebra support and mass errors were patched in dcc0216;
preexisting GlobalContraction and DegreeBounds failures also block the
full scheduled dependency chain. New proofs pending focused checks.

## Linear factor term fold (candidate)

PolyTLinearPart certifies the actual marked linear decoder term update
and bounded term fold with finite assignment data and the existing
insertion certificate. The initial scalar and retrieval term list are
explicit supplied inputs, so this does not certify their production.
The functional transport uses the actual schemeLinearPart term order
and a stated coordinate-read equality. Valid geographic width discharges
that equality at scheduled axes. No function-valued decoder oracle is
assumed by the certificate. Run 48562941282 compiled PolyTPolynomial,
PolynomialSupportBounds, GIRHostResult and PolyTBatchConsumer, with the
standard axiom set. Shared upstream proof elaboration and multiplication
repairs are in 5003f73. The new candidate awaits focused verification.


## Legacy execution retirement on #251

Delete ScheduledStreamExecution, ScheduledCountOutput, PreloadedOccurrenceLeaf,
and PhysicalGeographicLeaf, plus CoarseSimulationBlocks.consumer_block.
The old leaf wrappers depended on the retired serialized consumer and fixed
stack layouts. Keep the independent binomial block and polynomial-storage
bound. Remove the deleted modules from the GIR root. The focused selector
checks deleted-module importers; root removal triggers its broader build.
The previous receipts remain historical evidence, not active acceptance
certificates. C01 is now a candidate typed fragment, C03 open for typed
multiplicity. No claim that the new path has passed kernel checks or that
raw input generation, output encoding and the uniform machine theorem
are complete. Other physical producer and record utilities remain live
and are not covered by this execution-declaration retirement.
