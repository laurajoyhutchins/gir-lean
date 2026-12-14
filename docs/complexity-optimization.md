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

For width-three CNF let X = n+L+3. The typed counter has bounds of the form
K X^d 2^(v(n)+h(n)) in steps and K X^d 2^h(n) in encoded reachable state,
where v is the sparsification visit exponent and h is the geographic leaf
exponent. See `sparsifiedCounter_exact_subexponential` and
`wordCounter_exact_subexponential_on_width3`. The compiled time bound from
`host_cost_le` and `accepts_of_runs` is

    a (K+1)^(c+1) X^((d+1)(c+1)) 2^(v(n)+(c+1)h(n)).

The source does not expose numerical K,d,a,c or a final compiled space
certificate through this interface. The historical replay is not evidence
that the current source tree was replayed.

The first optimization investigation should separate actual leaf time and
space certificates: `denseCounter_exact_subexponential` currently supplies
the same polynomial F E for both. Sharper independent bounds may reduce the
compiler time envelope through its space dependence. Distinguish reducing a
loose bound from changing executable work. Then examine the dense traversal,
preparation, schedule and compiler constants before optimizing proof resources.

## Commands

    python3 scripts/inspect_proof.py complexity report --ref HEAD
    python3 scripts/inspect_proof.py complexity compare review.json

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
