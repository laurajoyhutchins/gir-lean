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
  "schema": 3,
  "kind": "resource-review",
  "subject": {
    "base_revision": "<base commit>",
    "candidate_revision": "<candidate commit>",
    "comparison_scope": "same contract, same fixed cost model"
  },
  "evidence": {
    "axes": {
      "algorithm_time": {"relation": "unknown"},
      "algorithm_space": {"relation": "unknown"}
    }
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
can use the PR artifact. The prepared and concrete-machine probes use the shared obligation bank,
which binds their exact checked object closure and toolchain. The report
exports the checked qualification trace, not a separate dependency graph.
Independent compiled workspace remains unresolved.

## Symbolic whole-machine profile

The replay reporter also recognizes the numbered-machine module when it is in
the qualified catalog. It typechecks the precise prepared storage and host phase
inequalities and the normalized compiled time theorem in that isolated Lean
environment. The JSON includes the module's transitive receipt key. It reports
named Lean terms for the host coefficient and degree without evaluating them;
The uniform typed coefficient, degree and exponent functions are data-valued
in the concrete witness, but are not numerically evaluated. Space via
compiled time is explicitly distinguished from an independent stack bound.
The presence of a symbolic profile does not establish tight runtime or a
numerically extracted whole-algorithm bound. The prepared time query and older
catalogs remain supported.

## Data-valued uniform envelopes

The candidate now retains the uniform typed coefficient, degree and exponent
functions in `concreteWordCounterWitness` and the compiled normal form in
`concreteCompiledTimeBound`. The replay probe checks its exact machine theorem
and reports named projections without expanding giant natural numbers. This is
not numerical extraction, nor an independent compiled workspace certificate.

## Coupled schedule and concrete resource witness integration

The coupled placement budget, direct retrieval-gap minimization, paired
binomial ratio and address-local padding from #344 now sit on top of the
existing numbered compiler and concrete resource proof from #310/#337/#340.
The previous standalone resource pipeline is superseded. The preparation
witness retains independent exponents Q and pQ; the dimension witness
charges dQ+4S rather than d(Q+4S); the prepared counter uses actual local
visits, giving 8*(E+1)^6 rather than 40372*(E+1)^8. These are changes to
the canonical inherited witness constructors, not duplicate proofs.
PolyTResourceOptimizer.concreteResourceWeights projects the existing
numbered producer and host degrees. Its incumbent identity ties the score
to concreteCompiledTimeExponent; its candidate optimum uses the full
exponent as the primary objective and typed workspace as the secondary
objective. Switching the actual schedule to that optimum and certifying
its construction cost remain separate work. Kernel qualification is pending;
the current executableMachine is a candidate, not a newly qualified theorem.


## Native compiler observations

Use the existing focused benchmark with an explicit observation mode:

```sh
python3 scripts/benchmark_compiled.py --out /tmp/gir-native-observation \
  --observe-compiler GIR.Complexity.Representation.SignedTotals
```

The ordinary uninstrumented elaboration and kernel timings are retained.
For each selected module, the optional observer additionally runs Lean's
native structured elapsed-time profiler (10 ms threshold) and final
compiler IR trace in two serial, isolated compilations using the same
Lake setup and compiler options. They must be separate because structured
trace export consumes the ordinary trace messages. The report references
the native Firefox Profiler-compatible JSON, raw logs and generated C,
with SHA-256 digests and primary object-byte comparisons against the
uninstrumented source recompile. Observation times include instrumentation
overhead and are not runtime benchmarks. Existing artifact and manifest
checks remain in force. Use a new output directory.

On the pinned Lean 4.36.0 source slice, the actual SignedTotals final IR
already contains specialized folds, borrowed arguments, reference-count
operations and conditional constructor reuse. The ownedTotals fold still
contains an Option.some construction and a call to the option equality
implementation. Inspect the existing native passes before proposing
additional specialization or source-level fusion. The native compiler's
behavior is separate from the formal bit-machine resource model; neither
matching object bytes nor an IR observation constitutes a resource proof
or qualification receipt.
