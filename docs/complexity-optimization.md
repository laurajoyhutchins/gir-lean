# Complexity optimization policy

Optimize the existing accepted problem, encoding, machine model, exactness
domain and axiom policy in this strict order:

1. Algorithm time: operational bit-machine step bound (not abstract arithmetic operations).
2. Algorithm space: maximum live encoded machine storage, with typed state size
   tracked separately until compiler space is established.
3. Proof time: kernel verification work under a fixed Lean toolchain and workload;
   report elaboration/build work separately.
4. Proof space: peak live verification memory under the same workload.
5. Written representation: renaming-invariant canonical source description
   length, with fixed encoding, import boundary and shared dependencies.

Do not use a weighted sum. Compare the first non-equal axis; a higher-priority
unknown blocks a lower-priority improvement. Preserve acceptance prerequisites
regardless of cost. A smaller upper bound is not necessarily a faster algorithm,
and equal asymptotic classes do not establish identical runtime. Compare
certified bounds, empirical performance and proof measurements on explicitly
named comparable scopes. Review incomparable functions instead of ranking them.

## Initial source inventory

For width-three CNF let X = n+L+3. The typed counter has independently
certified upper bounds K X^d 2^H(n) in steps and K X^d 2^G(n) in encoded
reachable state, with sublinear H and G. The DFS time exponent includes
the sparsification visit exponent; the workspace exponent does not.
See `wordCounter_exact_subexponential_on_width3` and
`sparsifiedCounter_exact_subexponential`. The compiled time bound is

    a (K+1)^(c+1) X^((d+1)(c+1)) 2^(H(n)+c G(n)).

The generic actual-program stack certificate `prefix_space_bound` gives
k(L+PT) for a run of at most T compiled steps, k stacks and maximum P pushes
per statement path. This is a time-derived bound, not an independent
workspace certificate. Finite control has fixed program-dependent size.

Use the Lean declarations `ConstructiveHost.Witness.polynomialProfile`
and `CompiledStackSpace.profile` for phase and resource allowances once
the concrete GIR compiler witness is instantiated. Do not copy their
numeric coefficients into Python. The report provides source pointers,
not generated numeric values or a benchmark. The independent workspace
experiment is not part of main. A change in a reviewed anchor suppresses
the old formulas rather than presenting them as current. Matching anchors
alone does not establish a transitive kernel replay.

Prioritize concrete witness instantiation and measurement of the dominant
operations before tightening further upper envelopes.

## Commands

    python3 scripts/inspect_proof.py complexity report --ref HEAD
    python3 scripts/inspect_proof.py complexity derive
    python3 scripts/inspect_proof.py complexity compare review.json

The derive command builds the prepared-counter module and evaluates the
current Lean declarations `preparedTimeCoefficient`, `preparedTimeDegree`
and `traversalLayers.length`. It typechecks a probe with the precise
`preparedTimeBound_le` inequality before emitting revision-tagged JSON.
It requires a clean tracked checkout and rejects a revision change during
the query. This reports typed steps in the physical dimension allowance E,
not compiled steps or measured runtime. The existential typed-space witness
and concrete compiled profile remain explicitly unresolved. The build and
probe are not an independent kernel replay. A build or parse failure emits
no resource record. No coefficients are maintained in Python.

The report reads committed Git blobs, not the dirty working tree; selected
source anchors identify the reviewed formulas, not full transitive qualification.
All five measurements start unknown. The comparison command applies policy to
reviewed relations supplied externally; it neither validates mathematical
evidence nor executes benchmarks. Example review:

```json
{
  "schema": 1,
  "base_revision": "<base commit>",
  "candidate_revision": "<candidate commit>",
  "comparison_scope": "same contract, same fixed cost model",
  "axes": {
    "algorithm_time": {"relation": "unknown"},
    "algorithm_space": {"relation": "unknown"}
  }
}
```

Relations are better, equal, worse or unknown. Non-unknown relations need an
evidence kind (certified, measured or reviewed) and an evidence reference.
Missing axes are unknown. CI may publish these inventories and comparison
results; it must not use unverified review inputs as a mathematical acceptance
gate. Add automatic measurement and qualified comparison before enforcing a
regression gate. No Lean source or theorem is changed by this inventory.

## Shared incremental verification

    python3 scripts/verify.py incremental --complexity-out .lake/gir-complexity.json

Use a new output path for each run. This command consumes the isolated
verified replay environment after fixtures, axiom checks and blueprint
validation, rather than performing a second Lake build. The report binds
the prepared module's transitive replay key and the fresh/reused module
counts to the clean revision. Both CI replay routes upload the profile
from the same qualification job; a main merge reusing an exact PR receipt
can use the PR artifact. This first integration still evaluates a cheap
Lean probe on each requested report; it does not cache extracted bounds
separately or infer an independent compiled space bound.


## Effective exponential rate

The report separates the base-2 exponent per original declared variable
from the polynomial in encoded input length. The symbolic compiled rate is
(H(n)+c G(n))/n. It is an upper-envelope rate, not an empirical slope.
The live derive/replay probe checks `theMachine_rate_envelope`, which retains
the actual exponent shapes of the same counter through preparation,
dense contraction, DFS and machine lowering. The existing acceptance theorem
and program are unchanged. In the notation below C is the actual terminal
density coefficient, t is the prepared time degree, and p,m,b,c are fixed
existential coefficients of the mathematical resource proof.

    J(n) = m*keyExponent(n) + 4*structuralExponent(C,n)
    H(n) = sparseVisitExponent(n) + max(keyExponent(n), t*J(n))
    G(n) = max(p*keyExponent(n), b*J(n))
    compiled exponent = H(n)+c*G(n)

The probe evaluates C, t, and exact rational samples of the sparse, key,
principal and support exponent allowances. It checks the shape equalities
against Lean, and binds the final theorem's transitive replay key. The
placement slack is not materialized: the integer may be too large even
to represent. Numeric full-machine rates remain unavailable until p,m,b,c
are made data-valued rather than existential proof witnesses.

For the current schedule s is the largest admitted scale in the logarithmic
input-size range, with a minimum of 3. The reviewed
primitive normalized upper orders are O(log(s)/s) for the principal
allowance, O(1/s) for sparsification, O(n^(-1/2)) for the placement slack,
and n^(-1+o(1)) for the key and support terms. The reporter propagates those orders through
sum, max and fixed scaling, retaining the largest upper order. This is a
source-level classification, not a new kernel theorem about the speed of
convergence and not a tight lower bound. The prepared and compiled time
exponents are different; the space exponent does not include DFS visits.

### Separate local visit and allocation allowances

The prepared typed-step envelope now uses the actual linear allocation
allowance 2E+1 and local/outer visit allowance E. The quadratic conversion
from physical to traversal dimensions remains a storage premise, not a
multiplier of the local color and assignment visit counts. The contraction
step charge is at most 4(E+1)^2, then the four actual cursor layers yield
8(E+1)^6 rather than 40372(E+1)^8. This tightens the time envelope for the
same counter without asserting a measured speedup or changing space.
The degree t in the rate report follows the Lean declaration automatically.

### Separate preparation growth from geographic enumeration

The physical dimension allowance is a product of the prepared representation
(and radix-list) size and a geographic factor. Rather than feed their sum
into the preparation polynomial, normalize only the representation factor
and multiply by the existing geographic bound afterwards. The resulting
exponent is m*keyExponent(n)+4*structuralExponent(C,n), not
m*(keyExponent(n)+4*structuralExponent(C,n)). The structural contribution
no longer inherits the preparation degree. The symbolic machine envelope
and the live report retain this separation. For m >= 1 the separated
exponent is no larger than the common exponent (see
`dimensionExponent_le_common`); the new polynomial witness may also differ.
The asymptotic order is unchanged and the numerical end-to-end constants
remain unresolved.

### Separate preparation steps from preparation workspace

The existing preparation_runs theorem charges 2^keyExponent(n)+1 typed
steps. The polynomial representation budget is a state-size allowance, not
an additional multiplier on that step exponent. Keep the preparation time
exponent exactly keyExponent(n) and use p*keyExponent(n) only for workspace.
The leaf composes time and space independently; the common-envelope theorem
is obtained by taking their maximum. This is a typed-step improvement;
compiled step costs still charge workspace through the compiler envelope.

### Resource-derived uniform scale

The generic bounded selector maximizes the admissible scale using the
same logarithmic resource budget used by the placement-slack theorem:

    B(s) = 4 + 8*universalK(4*s^5)*(log2(s^5)+1)
    2*B(s) <= log2(n+2)

The budget is monotone, and the selector bisects the logarithmic input
range. Its lower endpoint is feasible or the zero sentinel, and its
exclusive upper endpoint bounds all feasible candidates. With
L = floor(log2(n+2)), floor(log2(L))+1 rounds suffice for an interval of
width one; the compiler retains only the interval endpoints. The fixed
minimum of 3 preserves validity when no candidate at least 3 is feasible.
Once the minimum fits, the selected scale satisfies the budget, giving
placement slack at most sqrt(n+2). Every fixed scale eventually becomes
feasible. No root degree or asymptotic estimate is used in the selector.

Since B(s) = Theta(s^10*(log s)^2), the derived scale is eventually
Theta((log n/(log log n)^2)^(1/10)), and the principal normalized upper
order is O((log log n)^(6/5)/(log n)^(1/10)). This quantitative order is
a reviewed mathematical derivation, not a separate kernel theorem or a
runtime measurement. The minimum-scale fallback may apply far beyond
ordinary input sizes. The replacement is a candidate pending qualification.

### Address-local padding

For a fixed variable address v, only predicate types containing v can
contribute to the weighted reader load. They are covered by putting v in
one of the at most three positions, giving at most 1+2K+3K^2 types
instead of the entire cubic type universe. Keeping the per-type weight
in the existing load proof yields the sufficient preparation threshold

    3K + 3K^2(1+2K+3K^2) + K^2 databaseSizeRun(k),

where K=g^(2k). The preparation branch and its compiler use this actual
threshold. For K>=2 and g>=2, the resulting scheme slack is at most
16K^4, compared with the former 17K^5. Therefore the selector consumes
the logarithmic bound 4+8k*(floor(log2(g))+1) instead of
5+10k*(floor(log2(g))+1). The uniform asymptotic order stays the same;
the dominant logarithmic allowance is reduced by about 20%.
The old balance receipt remains a consequence of the same weighted
load proof. All new Lean proofs still require qualification.

### Parameterized retrieval width

The tail proof accepts an explicit positive doubling count t:
k(q,t)=2q²t and d(p,q,k)=k-floor(pk/q)-1. The sufficient certificate is
q*k*packetWidth(k) <= p*2^t. parametersForDoublings constructs the
same Parameters type used by the universal retrieval proof, with
the compact-budget and distance guarantees intact. The preceding closed-form uniform width used t=14+7*(floor(log2(q))+1),
derived from the existing packet-prefactor exponent bound. It is now
only the feasible endpoint for the minimum search below. The old width is only an auxiliary upper
envelope in the proof; it is not a second executable path. The
same width flows into the binary-search budget, compiler, preparation,
and physical resource bounds. This is a candidate pending qualification.

### Minimum sufficient doubling count

Before the geometric-tail improvement, the executable default chose the minimum positive t satisfying
q*k*(2*k+1) <= 2^t for k=2q²t. The former formula 14+7*(log2(q)+1)
is only a proved feasible endpoint. The bounded scan compares
floor(log2(q*k*(2*k+1)-1)) < t; no power of two, binomial table or
geographic database is built. The minimum theorem also covers all
candidates outside the scan. Monotonicity in q follows from the
monotonicity of the prefactor for fixed t and the minimum theorem.
The compiler bounds the scan using the binary digit length of q.
This optimizes the sufficient certificate, not the true minimum width
for the exact binomial-tail inequality. The asymptotic order is unchanged.

### Geometric binomial prefix

At k=2qm and d+2m<=k the adjacent coefficient ratio is at least
(q+1)/(q-1). Consequently 2*binomSum(2k,d)<=(q+1)*binom(2k,d),
by a natural-number induction. Together with the existing t-doubling
tail bound, the sufficient packet certificate becomes

    q*(q+1)*(2*k+1) <= p*2^(t+1).

The canonical p-independent default minimizes this condition at p=1.
The executable predicate is log2(packetPrefactor-1)<t+1. The previous
endpoint remains feasible because q+1<=2*k there. All existing
admissibility, minimality, and width monotonicity proofs use the new
prefactor; no binomial values are computed during parameter search.
The bound is sufficient, not an exact minimum of the full packet budget.

### Paired full-interval decay

For k=qm and m=qt, pair adjacent coefficient ratios with positive
denominators a,b satisfying a+b+m=2k+1. The numerator product is
(a+m)(b+m)=ab+m(2k+1); since ab<=k², the pair grows by at least
(q+2)/q. A sweep in both directions gives a squared inequality.
The integer second-order Bernoulli bound (q+2)^q>=4q^q for q>=2
then gives 2^t*binom(2k,d)<=binom(2k,k) for d+m<=k, after
cancelling the square and monotonicity up to k-m. Thus the same
geometric prefix and packet condition now work with k=q²t,
half the earlier width per doubling. The optimizer, compiler and
monotone geographic budget consume the new formula. This is a
candidate pending kernel qualification, not an exact tail optimum.

### Direct ambient-size parameter selection

The executable gap is the least positive m satisfying the exact
integer squared ratio certificate, with k=q*m:

    (q*(q+1)*(2*k+1))^2*q^m <= 4*(q+2)^m.

The old doubling argument only certifies a feasible endpoint
q*(14+7*(log2(q)+1)); no multiple-of-q constraint is imposed on m.
The search uses exact powers, not rounded logs. Its compiler needs a
unary bound on q, rather than merely a binary polynomial bound; the
geographic bisection clamps its candidate to the ambient log size.
The new jointParameterFits predicate states both the retrieval and
placement constraints directly in n. At a fixed scale, every feasible
gap is at least the minimum gap, hence it cannot have a lower placement
allowance. This proves equivalence to the existing maximum-scale
selection and lexicographic optimality (max scale, min gap). It is not
yet global minimization of the complete runtime envelope. The scan
cost can grow with numeric q; further binary-search or incremental
power reuse is worthwhile. All new Lean declarations require qualification.

The ambient selector caps its comparison budget at L/2+1. A cheap
placement floor (minimum gap one) is evaluated first. If it already
reaches the cap, the exact gap search is bypassed. A pointwise equality
to min(cap, actual budget) proves that this does not alter feasibility,
monotonicity, or the optimum. This is especially important for the
ordinary-input fallback case.

### Exact compiled-envelope objective (candidate)

The numerical resource functions now have arbitrary-scale forms, with
the existing scheduled definitions as their specialization. A data-valued
ResourceWeights record exposes the preparation-space, preparation-dimension,
dense-space and compiler-overhead degrees used by counterExponentShape
and theMachine_rate_envelope. envelope_shape identifies the exact
H+cG exponent with compiledExponentAt at the incumbent schedule. The
optimizer compares the full exponent first and the typed workspace
exponent second. It examines all feasible scales up to the incumbent
maximum, using the canonical minimum retrieval width at each. No
monotonicity of the score is assumed. The generic fold has an optimality
and range certificate; the optimized score is no worse than the incumbent
and inherits its sublinearity for each fixed weight tuple. In the
singleton scale case it does not evaluate the huge placement exponent.

This candidate is not yet the selected schedule of the compiled machine:
the fixed witness degrees are existential in the current final theorem.
They must be made data-valued and the optimizer's actual construction cost
and alternative-schedule resource proofs must be qualified before that
switch. The objective excludes the polynomial input factor, and does not
claim an exact minimum runtime or optimize the retrieval gap independently
of the already minimal width. The existing theorem is unchanged.

### Data-valued resource coefficients

The three typed exponent degrees now flow through certificate constructors:
EncodedSize.SizeBound.ofWitness transfers only the producer output length;
preparationBudgetOf composes parameter, direct-data and finishing bounds;
dimensionBudgetPolynomial composes the preparation and radix output bounds;
incrementBoundOf transfers the assignment output bound to its mass estimate;
preparedSpacePolynomial composes the contraction polynomial, affine cursor
storage fold and physical-to-traversal envelope. Separate coefficient and
degree data are retained through the actual preparation, dense, leaf, DFS
and word-counter proof paths. ConstructiveResourceProfile.Producers.weights
adds the existing host overhead degree and compiledProfile binds the resulting
exponent to the supplied executable host. The legacy existential theorems
are wrappers of the same proof paths. No Classical.choose is used to obtain
resource weights. The concrete producer and numbered host certificates still
need to be populated; the supplied-witness path does not claim that the
frozen classically selected theMachine has an executable profile. All changes
remain pending qualification.
