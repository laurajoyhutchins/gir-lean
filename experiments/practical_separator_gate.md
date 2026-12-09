# Practical graph-separator gate

This experiment investigates the practical resource target in
practical_resource_gate.md. It is independent of the uniform
subexponential proof. It establishes a finite written lower bound
on the specified unpruned all-axis assignment-bucket traversal,
not a lower bound on model counting or GIR in general.

## Boundary information

Fix an axis a, a partition of variables into g clusters of size
at most c, and an arbitrary predicate placement. A variable is a
boundary variable if at least one occurrence belongs to a predicate
in a different cluster. Denote the boundary set by B_a.

For an incidence e, let d_e be the maximum total marker degree of
its nonzero direct terms, with maximum zero for an empty list.
Assume the existing strong support admission sum_e d_e <= u*kappa.
At most u*kappa incidences have d_e>0, since degrees are integers.
This is a bound on incidences, NOT on the number of axes on which
some direct term is remote: a row can have different remote
supports in different axes.

Call a boundary variable good if it has a crossing incidence
with d_e=0. Every boundary variable which is not good has a
crossing incidence with d_e>0; these can be chosen distinctly
for distinct variables. Thus at least |B_a|-u*kappa boundary
variables are good.

Let the local split-advice label of a cluster determine its
contribution to the full advice. Assume the labels are computed
solely from their own cluster assignments, as in the proposed
cross-block bucket traversal. Fix all variables outside cluster s
to zero and fix all nongood variables inside s to zero. For a
good boundary variable j in s, choose a crossing incidence
with zero marker degree. All direct terms for that incidence
are in the predicate cluster on axis a, so they vanish under
this restriction. Exact retrieval recovers x_j from the full
advice (and any fixed constants). All other local labels are
constant. Thus the label of s distinguishes all choices of the
good bits in s. If b_s is their number, its domain Q[a,s]
has cardinality at least 2^b_s.

This argument needs neither linear advice nor integral
decoder coefficients; it also applies to a scaled exact
decoder or an explicit witness-labelled domain. It is an
information lower bound, not automatically a binary-rank
lower bound for nonlinear or rational decoding.

## Placement-independent witness certificates

Construct the primal graph of the CNF: connect distinct variables
when they occur in a common clause, irrespective of sign.
Any edge between two nonboundary variables lies within a single
cluster, since both variables must have the color of the common
predicate. Every connected component of the induced graph
after deleting B_a therefore has size at most c.

A certificate consisting of b pairwise vertex-disjoint connected
sets of c+1 variables proves |B_a|>=b, independent of predicate
placement or variable coloring satisfying the cap. Each set
must contain a boundary variable. The graph, witnesses and
connectivity can be checked directly without an optimizer or
a probabilistic assumption. The greedy witness search is only
a heuristic for finding a strong certificate; it need not find
a maximum packing.

Put z=max(0,b-u*kappa). On each axis sum_s b_s >= z.
For n variables and g clusters, write

    E_min(n,g) = (g-r) 2^f + r 2^(f+1),
    f=floor(n/g), r=n mod g.

Balancing nonnegative integer cluster sizes minimizes their
exponential sum. The bucket visit formula on one axis is

    D sum_s 2^n_s product_{t!=s} Q[a,t],
    D=sum_{j=0}^kappa binomial(M,j).

Using the information lower bound, this is at least
D 2^B E_min(n-B,g), B=sum_s b_s. The function
2^B E_min(n-B,g) is nondecreasing in B (equivalently,
removing one free variable reduces E_min by at most a factor two).
Including the proposed assignment indexing visits gives

    V >= u (D 2^z E_min(n-z,g) + E_min(n,g)).

This result assumes the full selection-prefix traversal,
the stronger support gate, the uniform cluster cap on all axes,
and explicit assignment indexing. It does not apply unchanged
to axis-specific pruning, symbolic contractions, more general
ownership rules, or a different local counting algorithm.
The bound can be weak for large u since u*kappa can exceed b.

## 1,000-variable results

Use the same signed three-permutation incidence fixtures as
practical_resource_gate.mjs, seeds 42 and 123. The witness
search grows connected sets of c+1 vertices in 64 deterministic
shuffled BFS orders and retains the largest packing. The
sweep emits the actual witness sets for independent checking.

For u=2 and kappa=0:

| clusters | cap c | b (seed 42) | b (seed 123) | log2 lower visits, seed 42 |
|---:|---:|---:|---:|---:|
| 32 | 32 | 29 | 29 | 65.4263 |
| 48 | 21 | 43 | 44 | 69.5392 |
| 64 | 16 | 56 | 56 | 77.8074 |
| 128 | 8 | 105 | 106 | 119.9944 |
| 256 | 4 | 186 | 185 | 198.2384 |

All 30 tested (seed,g,kappa) combinations with u=2 and
kappa in {0,1,2} exceed the optimistic 2^41.711 visit budget.
The smallest lower bound is 2^65.4263. This rules out all
placements and advice constructions satisfying the listed
conditions on these particular synthetic formulas, not just
the previous small retrieval parameter grid. It does not
establish hardness of those formulas for other counters or
exclude large-axis or pruned selection designs.

## Constructive zero-marker baseline

For fixed variable and predicate placement, publishing the
bits of exactly the boundary variables is sufficient for
zero-marker retrieval: use advice for those variables and
direct local reads for all others. The information argument
at kappa=0 proves optimality of the total local advice
cardinality 2^|B_a| for that placement. Optimizing the
placement is thus a graph separation problem at zero marker
degree. A small separator is not by itself sufficient:
its residual components and boundary variables must fit
within the prescribed cluster packing.

The reference implementation selects a predicate color by
plurality of its incident variable colors, publishes all
resulting boundary bits, and evaluates clause factors on
each cluster's remaining assignments, for each boundary
assignment. This is ordinary exact separator conditioning,
not a new general #SAT algorithm. No bucket index is needed
for this particular label because its fibres are Boolean
subcubes. It provides a simple baseline for comparing more
general retrieval designs on the same partition. Its exact
visit count is sum_s 2^(n_s+|B|-b_s), where b_s is now the
number of published bits of s. A cap refuses exponential
experiments rather than claiming they have executed.

## Reproduce and verification

    node experiments/practical_separator_gate.mjs --test
    node experiments/practical_separator_gate.mjs 1000 42
    node experiments/practical_separator_gate.mjs 1000 123

The graph-packing and integer-bound function definitions
were executed for both 1000-variable fixtures. All witness
sets passed connectivity, cardinality and disjointness checks.
The reference zero-marker scheme matched exhaustive exact
counts on 100 small generated formulas, including empty
clauses, repeated literals, unused variables and empty clusters
as permitted by the generator. The test also checked witness
lower bounds and rejection of duplicated witnesses.
The Node CLI wrapper and Lean correspondence are not
qualified. No timed end-to-end 1000-variable count was done.

## Research implication

The previous rank diagnostic found a problem with specific
retrieval schemes. The separator gate now exposes a more
general limitation of the zero/small-marker, few-axis,
balanced-cluster traversal on these fixtures. Low-rank
retrieval alone cannot remove it under these assumptions.
Prioritize a different selection/contraction strategy and
nonuniform axis ownership, alongside retrieval design.
Use separator conditioning as a baseline on structured
instances; do not confuse it with a subexponential
worst-case solution.
