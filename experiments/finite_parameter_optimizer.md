# Finite GIR parameter optimization

Independent finite experiment following Mazor and Pass (ECCC TR26-347) and
the repository retrieval and complexity blueprint. This is not a new
counting implementation, a Lean proof, or a machine-time bound.

## Run

```sh
node experiments/finite_parameter_optimizer.mjs --test
node experiments/finite_parameter_optimizer.mjs --ring 30
node experiments/finite_parameter_optimizer.mjs input.json
```

Input JSON has `n` (declared variables), `clauses` (arrays of signed,
one-based literals), and optional `search`, e.g.
`{"n":3,"clauses":[[1,-2,3]],"search":{"gs":[2,3],"ks":[1,2],"adviceBits":3,"maxCluster":2}}`.
Only width-three and occurrence-degree-three inputs are admitted; the
experiment does not include sparsification, occurrence reduction or
unused-variable restoration. All exact large integers are emitted as
decimal strings. Logarithms are approximate and used for reporting only.

Search exhaustively over the declared g, k, r and address ordering
(radix or balanced shear). Minimize the exact unpruned assignment-visit
envelope, not elapsed time or bit operations. Optional advice-bit and
cluster-capacity constraints reject configurations; computational search
limits exclude configurations without establishing mathematical
infeasibility. An optimum is only relative to evaluated configurations.
The experimental order, split convention and hint representation are
not yet checked against the current Lean executable.

## Exact counts

- Full capacity L = binomial(2k,k), number of full hint keys =
  sum_{j<=r} binomial(2k,j), and conservative packet size (2k+1)
  times that number.
- Rank incidences per endpoint pair and allocate occupied keys
  (copy number, swapped address pair). No traversal of the complete
  geographic address space or unoccupied types/blocks is necessary.
- Enumerate hint keys contained in the complement of at least one
  occupied slot. For a hint with h occupied contributing slots, use
  the integer interval [0,h] and width ceil(log2(h+1)).
  Count full and split Cartesian domains separately; actual joint
  images can be smaller. Dropped keys have value zero identically.
  Split orientation is slot bit zero; its support is local to the
  corresponding block label. Partial values fit the full coordinate
  domains.
- Compute direct coefficients by the closed-form binomial formula,
  aggregate by global variable, check locality, and compute the
  per-incidence maximum degree. Set cutoff to ceil(sum(degrees)/(2k))
  to satisfy the existing stronger ownership degree condition.
- For axis a, let B[a] be split-advice candidates and E[a] the sum of
  2^cluster_size across all clusters. The visit count is
  A * D * sum_a B[a]*E[a], where D is the binomial prefix for selections.
  Also report a hypothetical axis-pruned count, replacing M in that
  prefix by the number of incidences with nonzero remote coefficients.
  The latter is not used to select the optimum; integration requires a
  pruning correctness theorem.
- Exact visit counts are not an end-to-end cost estimate. Preparation,
  memory, arithmetic, sparse support and machine overhead remain to
  be modeled. The reference 2^n is an assignment count, not time.

## Initial finite sweep

Synthetic cyclic clauses (x_i OR x_{i+1} OR x_{i+2}), n clauses and
n variables, indices modulo n. These are structured fixtures, not
representative hard random 3-SAT instances. Search g=2,3,4; k=1,2,3,4;
all 0<=r<k and both orderings: 60 evaluated configurations per n,
no resource exclusions and no imposed advice/cluster cap.

| n | g | k | r | log2 visits | log2 visits - n | occupied blocks | advice bits | max cluster | cutoff |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 2 | 1 | 0 | 63.27 | 51.27 | 27 | 36 | 6 | 0 |
| 30 | 2 | 1 | 0 | 138.25 | 108.25 | 52 | 90 | 15 | 0 |
| 60 | 2 | 1 | 0 | 267.81 | 207.81 | 95 | 180 | 30 | 0 |
| 120 | 2 | 1 | 0 | 533.62 | 413.62 | 188 | 360 | 60 | 0 |
| 300 | 3 | 1 | 0 | 1285.02 | 985.02 | 477 | 900 | 100 | 0 |

All winners use the balanced ordering. No visit-count crossover in
this small search. The reported bits are for the fixed-width
encoding, not log2 of the domain. These results point toward advice
amortization and joint-domain compression rather than polynomial
micro-optimization as immediate priorities. The direct branch is
not a candidate here; brute-force assignment count is a reference.

## Verification and next steps

The self-test was executed on the same function definitions before
serialization into this module, in a JavaScript runtime: exhaustive
coefficient identity for all constant-weight slot pairs for k<=4;
cluster balance, empty-input convention, codec capacity, degree gate,
pruned count inequality, resource-limit exclusion and bounded-search
minimum. The Node CLI and Lean correspondence have not been run or
qualified. No Lean files or proof schedules change.

Next: exact binomial-only screening for larger parameters, compressed
joint advice domains with local decomposition, improve slot assignment
rather than allocating every endpoint-pair prefix independently,
certify the general finite admission interface, instrument the actual
Lean enumeration, and add factor-support and bit-cost accounting.
Retain the proved uniform schedule as the independent asymptotic
baseline.
