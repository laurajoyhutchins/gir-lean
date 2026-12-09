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

## Joint advice domains and compatible full/split pairs

For each occupied block, let H be the image of the full hint vector
on Boolean assignments of its distinct variables, and L_a and R_a
the corresponding left and right images. Repeated variable slots
are combined into one weighted column, not treated as independent bits.
Each image is computed by the recurrence S_0={0},
S_{i+1}=S_i union (S_i+c_i). A mixed-radix integer encoding uses
coordinate radices one greater than the full hint maxima, so all
full and partial vectors and left/right sums have no carries.
The integer recurrence therefore counts distinct vectors exactly.
The block products may contain globally inconsistent advice values
when variables are shared across blocks; no claim of exact global
image size is made.

For axis a, enumerate compatible pairs (l,r) in L_a x R_a
with l+r in H. The map (l,r) -> (eta=l+r,gamma=l) is injective,
and its inverse is (eta,gamma) -> (gamma,eta-gamma).
Every genuine assignment gives one such pair per block; a discarded
pair has a zero local indicator on all assignments. This argument
preserves the written split-advice identity. It is not yet a Lean
theorem or a modified counting implementation. If the cap on
image construction or pair testing is reached, report a conservative
upper bound, not an exact count: |L| min(|H|,|R|), using valid
cardinality upper bounds. The existing rectangular coordinate
domains provide the unconditional fallback. Exactness flags refer
to the blockwise product, never the global image.

The objective for the proposed compatible-pair traversal is
D * sum_a E_a * product_b compatible_pairs[a,b].
It avoids multiplying by the independent full advice count again.
The existing Cartesian objective remains the default.
`jointPacketBits` is the sum of the minimum fixed-width index
lengths for the exact block images; it is not a verified codec
or a substitute for the currently enforced rectangular advice cap.
The preparation cost of computing and indexing these images must
be included in a future time estimate. State and cell caps are
per block, not a bound on total preparation time or memory.

```sh
node experiments/finite_parameter_optimizer.mjs --ring 30 joint
node experiments/finite_parameter_optimizer.mjs --screen 1 10 4096 8192 16384 32768
```

JSON search option `"objective":"joint"` selects the new score.
The limits `maxJointStates`, `maxJointPairs`, and `maxJointCells`
bound per-block evaluation and trigger conservative fallback.

### Extended finite sweep

An independent JS reference calculation over the same 60 configurations
per size reproduced the original Cartesian minima and evaluated the new
compatible-pair objective without state or pair cap exclusions.
All minima in this table use radix placement, g=4, r=1, and cutoff=0.
Logarithms are approximate; the search used exact integer counts.

| n | best k | old min log2 visits | joint min log2 visits | reduction in log2 visits |
|---:|---:|---:|---:|---:|
| 12 | 3 | 63.27 | 26.01 | 37.26 |
| 30 | 4 | 138.25 | 62.32 | 75.93 |
| 60 | 4 | 267.81 | 122.32 | 145.49 |
| 120 | 4 | 533.62 | 298.00 | 235.62 |
| 300 | 4 | 1285.02 | 837.58 | 447.44 |

Still no crossover. These are visit counts for a prospective traversal,
not measured runtime. The new objective changes the optimum substantially.

### Large-k binomial screening

For global delta=p/q, the conservative large-branch robust fraction
is delta/4. Without generating slots, addresses or hints, take the
least cutoff satisfying 4q(k-r-1)<=pk and test the exact inequality
4q(2k+1) sum_{j<=r} binomial(2k,j) <= p binomial(2k,k).
Monotonicity of the hint prefix means failure of this cutoff excludes
all cutoffs satisfying that distance bound, for this k and full
fixed-width packet model. It does not exclude occupied or compressed
schemes. The screen returns logarithms of capacity, hint count, and
packet size for reporting; all feasibility tests use BigInt arithmetic.

| global delta | first feasible tested power of two k (16..32768) | log2 block capacity |
|---:|---:|---:|
| 0.4 | 2048 | 4089.67 |
| 0.2 | 8192 | 16376.67 |
| 0.1 | 32768 | 65527.67 |

These are not minimum integer k, and do not certify placement or a
favorable counting cost. They reveal the enormous capacity of the
unrestricted full-block construction even with exact binomial budgets.

The new helper self-tests were executed on the same function definitions
before serialization: 126 occupied-block cases (including repeated
variables) against a direct tuple-image oracle, conservative fallback
checks, and 27 screens against exhaustive cutoff search. The independent
reference sweep reproduces the earlier Cartesian results. The integrated
Node CLI and Lean correspondence have not been qualified in this session.

## Cross-block cluster images, separator witnesses and assignment buckets

For fixed axis a, each individual split-advice row belongs to precisely
one cluster. Combine all rows across all blocks with that same cluster
into a local map J[a,s] on the cluster's Boolean cube. The joint split
vector is a concatenation of these maps. Its exact attainable image
therefore factors into a product over clusters. Given a joint split
vector, reconstruct each full hint by adding its two sides; the local
tests enforce exactly the split vector, including when both sides of
a block lie in the same cluster. Every assignment has exactly one
joint split vector. Thus summing over these vectors instead of the
independent blockwise compatible pairs preserves the split-advice
identity and does not require a nonlocal test.

Within a cluster, a row-variable bipartite support graph decomposes
into connected components. Their image sizes multiply. Mixed-radix
subset-sum DP counts the image of each component (identical columns
are grouped by multiplicity). The state cap is enforced during
insertion. If a component exceeds the cap, try removing an articulation
variable and recursively count the residual components. Condition on
the removed variable's Boolean value, carried as an explicit witness
tag. Because the map is linear, the conditional residual image is a
translation independent of the tag; its size is unchanged. The tagged
domain has size 2 times the product of the residual sizes. Tags are
part of the candidate identity and must be checked by local indicators;
merely concatenating translated untagged domains would duplicate
assignments. If no separator is found or the recursion budget is
exhausted, use the full Boolean assignment of the remaining component
as a witness label. These fallbacks count a larger *tagged* domain,
not the original untagged image, and are not free to enumerate.

Let Q[a,s] be the number of local labels (split vector plus any
witness tags); Q[a]=product_s Q[a,s]. Every local assignment gives
exactly one label, so Q[a,s]<=2^n[a,s], even with witness fallback.
The cross-block traversal visit count is D*sum_a Q[a]*E[a].
There is a second opportunity: partition local assignments once into
buckets by their local label. Across all global labels, each cluster's
assignments are visited once for each combination of other cluster
labels, for the count

  V_bucket = D * sum_a sum_s 2^n[a,s] * product_{t!=s} Q[a,t].

The bucket objective additionally charges sum_a E[a] assignment
indexing visits. This is still not total preparation or bit cost:
bucket memory, computing and comparing labels, reconstructing advice,
selection, factor evaluation, sparse polynomials, and materialization
of tagged domains are excluded. Factors can depend on other labels
through full advice, so the local assignment visits cannot in general
be further cached solely by their own label. All these are prospective
traversal variants, not changes to the Lean counting engine.

Use `--ring 30 cross` or `--ring 30 bucket` (or JSON search objective
cross/bucket). The experimental helper reports DP transitions, peak
states, aborted computations, separator trials, component sizes,
witness counts and hint-cell counts. The cell cap is per axis;
state and separator budgets are per component/path, not total-work
guarantees. A cell-cap exclusion is not a mathematical infeasibility
certificate. An exact flag on the returned local count refers to the
chosen witness-labelled domain; a positive tag count means this may
exceed the original image. No index codec, tag iterator or bucket
construction has been qualified against Lean.

### Independent cross-block reference sweep

A separate reference implementation used component image DP capped
at 4096 states and full Boolean witness fallback (no separator search).
Same 60 configurations per size as before. The winning configurations
did not use witnesses or hit the image cap. These results are not a
claim that the integrated separator search has been executed end to end.

| n | joint minimum log2 visits | cross minimum | bucket minimum (incl. indexing) |
|---:|---:|---:|---:|
| 12 | 26.01 | 18.00 | 14.02237 |
| 30 | 62.32 | 40.58496 | 32.00004 |
| 60 | 122.32 | 78.00 | 62.00000 |
| 120 | 298.00 | 153.00 | 122.00 |
| 300 | 837.58 | 378.00 | 302.00 |

Cross minima use g=4,k=1,r=0, balanced ordering; bucket minima
use g=2,k=1,r=0, balanced ordering. All have cutoff zero.
No crossover: the bucket minimum approaches four times 2^n in
assignment visits. If every local label map is injective, Q[a,s]
equals 2^n[a,s], and each cluster contributes exactly 2^n visits
per selection for that axis. Compression has exposed the actual
information burden rather than an artificial Cartesian blowup.
The next useful task is to search for placements/retrieval schemes
whose advice maps genuinely lose information while retaining the
required direct-read locality and acceptable selection count. Also
when total marker degree is zero, only the first axis can own a
monomial, so skipping the other axes is a potential separate
correctness-preserving optimization.

Cross helper tests: 80 synthetic local-side fixtures against the
exact Boolean image, including repeated variables and shared blocks,
plus 24 bounded-state chain tests and their untagged image checks.
Locality, empty-side handling, witness bounds and cap exclusions were
checked in the JavaScript runtime before serialization. The integrated
Node CLI and the Lean correspondence remain unqualified.
