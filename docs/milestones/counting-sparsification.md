# Disjoint counting sparsification: exact composition candidate

The recovered OpenAI deterministic disjoint traversal is used unchanged.
The native scheduled geographic leaf is now proved exact by the merged
`GIR.Counting.scheduledRun_exact` (#11), and the merged occurrence
reduction theorem (#7) restores the factor `2^unused` and proves graph
admission. No reference enumeration occurs on the executable path.

Candidate public results in `GIR.Results.ExactSparsification`:
* `scheduledSparseRun_exact`: the actual auto-fueled raw width-three
  computation, with only parameter and width constraints.
* `canonical_terminal_contract`: explicit 4 M^2 n reduced-size bound,
  validGraph admission, and exact multiplicity identity.
* `scheduledSparseRun_actual_visit_bound`: the actual completed
  nonidle steps satisfy the sharp rational-rate bound; the large
  automatic stopping budget is not the number of steps.

The visit-accounting relation is proof-only and uses exactly the actual
`stepRun`. Its determinism and successful-run extraction were checked
locally with a parameterized transition in Lean 4.34.1; full exact-head
kernel and axiom qualification are still required. The entire exact
composition must pass the pinned Lake build, blueprint audit and clean
kernel replay before qualification. Per-transition bit costs, uniform
parameter selection and the final machine-time theorem belong to #8
and #12, not this functional theorem.

Vendored code attribution: see NOTICE and vendor/SOURCES.json.
