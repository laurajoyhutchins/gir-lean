# Practical 1,000-variable GIR design gate

This is a prospective engineering target, independent of the primary
uniform subexponential proof. It is not a benchmark of the runtime
of the Lean counter or a bound on all possible GIR algorithms.

## Resource contract

Target 1,000 variables; one hour; 32 GiB RAM. For early design screening,
assume 1e9 assignment visits/second and 16 bytes per materialized bucket
entry. These are optimistic modeling assumptions, not measured rates or
a competition specification. The visit budget is 3,600,000,000,000
(about 2^41.711). A materialized index fitting 2^31 entries consumes
the full memory budget; actual memory must be lower to leave space for
advice labels, factors, temporary objects and the executable.

Track separate gates:
- Exactness: independent differential counts on small formulas; kernel
  qualification of the same executable to be timed.
- Preparation, counting and output: measure separately and together.
- Actual time <= 3600 seconds and peak resident memory <= 32 GiB on a
  disclosed machine, with complete input and output.
- Comparison with exhaustive enumeration at small sizes, and established
  exact counters at larger sizes on identical inputs and hardware.
- Resource-model admission is only a preliminary screen; a pass does not
  establish practical performance. A failure of a mathematical lower
  bound excludes only the specified traversal, not all algorithms.

## Necessary structural bounds

For n variables and g clusters, write n=g f+r, 0<=r<g. Convexity of
2^x gives the smallest possible sum of local assignment counts:

    E_min=(g-r) 2^f+r 2^(f+1).

Let D=sum_{j=0}^cutoff binomial(M,j), M the number of incidences.
For the proposed unpruned all-axis bucket traversal with u axes,
even when every advice domain is a singleton, its visit count including
index construction is >= u E_min(D+1). The index model charges E_min
entries per active axis; axes can be processed sequentially. This is
not a memory lower bound on implicit, streamed, or recomputed buckets.

At n=1000, M=3000, u=2 (optimistic minimum), the exact structural
screen under the default visit and memory assumptions gives:

| g | maximum cutoff with visit budget | explicit index fits alone |
|---:|---:|---|
| 16 | none | no |
| 24 | none | no |
| 32 | 0 | no |
| 48 | 1 | yes |
| 64 | 1 | yes |
| 128 | 2 | yes |
| 256 | 2 | yes |

These are necessary structural conditions before paying for advice.
Increasing the axis count or charging actual polynomial work makes
the budget tighter.

## A rigorous advice-information lower bound

For each axis a and cluster s, let A[a,s] be the integer matrix of
local split-advice rows versus Boolean variables. Repeated occurrences
contribute their multiplicity to the matrix. Reduce modulo two and
compute binary rank rho[a,s] by exact XOR elimination. The reduction
of the integer advice image modulo two contains the entire binary
linear image, because the Boolean cube is also F2^n. Therefore

    Q[a,s] >= 2^rho[a,s].

This bound is valid for the original integer image and any
witness-labelled refinement that maps surjectively to that image.
It is not an estimate based on statistical entropy. The bound yields

    V_bucket >=
      sum_a (E[a] + D sum_s 2^(n[a,s] + sum_{t!=s} rho[a,t])).

Since rho[a,s]<=n[a,s], each summand in the inner sum is at least
2^rho[a], where rho[a]=sum_s rho[a,s]. Consequently even a single
axis requires D*g*2^rho[a] visits in this model. For g=64, D=1,
this implies rho[a]<=35 (floor(log2(budget/g))); when cutoff=1
and M=3000, rho[a]<=24. These are optimistic necessary ceilings,
before other axes or indexing. A full rank of 1000 is fatal
to this traversal irrespective of representation compression.

## Reproducible finite experiment

    node experiments/practical_resource_gate.mjs --test
    node experiments/practical_resource_gate.mjs
    node experiments/practical_resource_gate.mjs --benchmark 1000 42
    node experiments/practical_resource_gate.mjs --benchmark 1000 123

The deterministic synthetic fixture uses three independently shuffled
permutations (one occurrence of each variable per permutation) and
seeded literal signs; repeated variables within a clause are allowed.
Every variable has incidence degree three. This is not a hardness
benchmark; the formulas can have exploitable structure. The generator
is a reproducible LCG-based test source, not a cryptographic random
source or a claim of uniform sampling.

Search g in {32,64,128}, k in {1,2,3}, r in {0,k-1} (deduplicated),
balanced variable ordering, predicate placements type and greedy.
30 configurations per seed. Joint and cross-image DP caps are
intentionally low; valid witness-domain upper bounds and independent
binary rank lower bounds remain available after DP fallback.
All 60 configurations were evaluated without resource exclusions;
all 60 failed the mathematical lower bound on the specified
assignment-visit model. For both seeds, every evaluated axis has
rank exactly 1000. The best lower bound is just over 2^1006 visits
(g=32,k=1,r=0, cutoff=0); the best among configurations whose
materialized index alone fits the memory model is just over 2^1007.
Cutoffs range from 0 to 16. This is a rigorous finite diagnostic of
the tested placement/advice model, not a proof about arbitrary
placements, compressed traversal alternatives, single-level advice,
or the original asymptotic schedule.

## Consequence for retrieval design

Optimizing the encoding of an injective advice map cannot make this
traversal practical. Evaluate candidate retrieval constructions by
the rank gate *before* expanding polynomial factors. Aim to reduce
rank from 1000 to at most a few dozen per axis while keeping marker
selection cutoff extremely small, balanced clusters and exact recovery.
Low binary rank is necessary here but not sufficient: the integer
image can be much larger than its mod-two projection.

Next design tasks:
1. Minimize actual split-advice rank and integer image jointly with
   direct-read support and cluster assignment size. Use the single-level
   decoder and alternative families as candidates, not presumed passes.
2. Explore joint slot assignment and predicate placement to create useful
   low-rank shared hints; verify recovery coefficientwise and apply the
   locality gate on each axis.
3. Investigate selection enumeration that does not traverse all masks
   through the global cutoff; the current lower bound is traversal-specific.
4. Measure complete resource usage on small instances, with a real
   runner and exact count comparison. Add curated hard benchmark
   sources and independent model counters only after that infrastructure
   is available. No actual timed counting has been done in this session.

Verification: fetched the committed JS module sources via GitHub and
executed their function bodies in a JS runtime after stripping imports,
exports and CLI entrypoints and supplying actual imported functions.
Existing optimizer, joint domain, load balancing and cross-domain
self-tests passed, including rank-bound assertions. The new structural
gate test covered 35 budget configurations, regular fixture degree and
an injective rank example. Both 1,000-variable sweeps ran using the
actual committed estimator function bodies. The Node CLI wrapper and
Lean executable are still unqualified.
