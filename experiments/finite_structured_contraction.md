# Structured selection and coefficient contraction

Independent experiment for the practical GIR research track. The
current Lean counting engine and uniform schedule are unchanged.
The new algebra and factor traversal are tested but not kernel
qualified. They do not prove an operational complexity theorem.

## Nonuniform ownership

For an axis order pi and nonnegative cutoffs kappa[a], own a monomial
of exponent e by the first axis a in that order satisfying
e[a]<=kappa[a]. If sum_a e[a]<=D_max, a sufficient coverage
condition is

    sum_a (kappa[a]+1) > D_max.

This follows by contradiction if all axes fail. It is strictly
weaker than the uniform executable's existing strong degree gate
when there is spare integrality slack. This is a new prospective
admission interface, not a relaxation made to the existing theorem.
For arbitrary nonnegative additive per-axis cost tables, minimize
their sum by dynamic programming over capped accumulated cutoff
budget max(0,D_max-u+1). This is an exact optimizer for the declared
table and coverage constraint, not necessarily the minimum real
runtime: polynomial support and ownership order may couple costs.

One can certify coverage more tightly using coordinate or weighted
degree bounds. If a single axis has a certified maximum exponent
no greater than its cutoff, and is first, all other axes can be
omitted. Total-degree coverage is sufficient but not necessary.

## Quotient marker algebra

For a given owner axis a, let P be the earlier axes in the chosen
order. Project a monomial as follows:

- If e[a]>kappa[a], map it to zero.
- Keep e[a] exactly.
- For each earlier axis b, keep min(e[b],kappa[b]+1).
- Forget every later-axis exponent (evaluate those markers at one).

Add signed coefficients of identical projected monomials. Product
uses exponent addition followed by saturation at the earlier
thresholds and truncation at the current cutoff.

This is a ring homomorphism from the ordinary integer polynomial
ring to the finite quotient with relations

    t_a^(kappa[a]+1)=0
    t_b^(kappa[b]+2)=t_b^(kappa[b]+1)  (b earlier)
    t_c=1                           (c later).

The relations hold for multiplication by any monomial: once a
current exponent is overweight it remains overweight; once an
earlier exponent is saturated it remains saturated. Forgetting
later exponents commutes with addition. Thus projection commutes
with sums and products, including all signed cancellation.

The owned observation sums the coefficients whose earlier
coordinates are all saturated. This equals the ordinary owned
coefficient sum before projection. It can be performed after the
entire contraction; applying the observation itself prematurely
would not generally preserve products.

The quotient's dense support ceiling is

    (kappa[a]+1) product_{b earlier}(kappa[b]+2).

For a first owner with cutoff zero, its quotient is just the
integers. For a first owner with cutoff 63, only 64 marker
exponents are possible, irrespective of the number of later axes.
This is a support ceiling, not an arithmetic cost or a memory
guarantee. The experiment uses exact BigInt coefficients and
sparse maps, not native fixed-width arithmetic.

## Selection factor graph

For fixed full/split advice and axis a, let J be the binary
selection vector over incidences whose remote polynomial R is
structurally nonzero. An incidence with R=0 cannot contribute when
selected, so it can be excluded without touching the reference.

Each cluster s has a table F_s indexed by just the selection bits
whose predicate cluster or remote target cluster is s. Its entry
is the local assignment sum of the existing local factors and
advice indicator, computed in the quotient. In particular the
signed CNF expansion places the predicate's unselected factors
in its predicate cluster and the selected signed remote terms in
their variable clusters. Each selected remote term retains its
original marker vector, including t_a exactly once.

Then the required contraction is

    sum_J product_s F_s(J restricted to scope_s).

This is a finite sum-product network over selection bits, in the
commutative quotient ring. A selection bit touches at most two
cluster factors by two-locality. Eliminate a bit by joining its
incident tables on shared bits, multiplying their polynomial
entries, summing its two values, and replacing them by the resulting
factor. Repeating this identity eliminates all bits, without a
global incidence-mask traversal. The proof is distributivity and
finite-sum interchange, not an approximation or heuristic pruning.

At initial table construction only local patterns of Hamming
weight <=kappa[a] are necessary: any overweight local restriction
has an overweight global mask, and each selected incidence supplies
exactly one t_a in its remote term. All such global terms vanish
in the quotient. Missing rows denote zero. Local pattern count
is therefore sum_{j<=kappa[a]} binomial(scope_size,j), not 2^scope_size.
This is safe even if some selected terms are later zero or cancel.

The current greedy elimination chooses the smallest union scope
with a deterministic tie break. Sparse table joins still use nested
row-pair scans. Large induced scopes, large coefficients and dense
marker products can remain expensive. Input scope, local assignment
visits and intermediate table row counts have refusal caps. There
is not yet a complete bound on pair scans, polynomial support,
memory, or all advice tuples. The prototype accepts a local fibre
indicator as a function; it relies on this indicator actually
implementing the same fixed advice fibre. It is not a generic
scheme validator or replacement for SchemeValid.

## Reproduce

    node experiments/finite_structured_contraction.mjs
    node experiments/finite_structured_gir.mjs
    node experiments/finite_structured_gir.mjs --chain 64

The generic helper passed 521 signed owned-observation comparisons
against direct full-polynomial multiplication, 150 factor network
comparisons against explicit assignments of selection bits, and 150
cutoff optimization comparisons against exhaustive cap vectors.
The CNF helper passed 80 small formulas, 561 owned contractions
against an independently expanded global reference in the quotient,
and exact final counts against Boolean enumeration. Fixtures use
arbitrary small placements, direct reads and signed paired-variable
sum advice with two-local support; each advice pair has the same
address on every axis. Repeated literals, empty clauses and
unoccupied clusters are allowed. It also checked local prefix
cardinality and uniqueness for all scopes <=9 and all cutoffs.

The 64-variable chain has clauses (x_i OR x_{i+1}), i=1..63,
two identical axes, one variable per cluster, no advice, direct
reads, and the first-axis cutoff 63 (every exponent <=63).
Thus only the first axis contributes. Exact count is F_66.

| Quantity | Value |
|---|---:|
| Global remote selection masks | 2^63 |
| Local assignment visits constructing tables | 504 |
| Factor row-pair tests | 376 |
| Selection variables eliminated | 63 |
| Maximum local or joined selection scope | 2 |
| Peak nonzero factor rows | 3 |
| Exact count | 27777890035288 |

These are actual counters from the experimental function bodies,
not runtime measurements or a benchmark against a modern counter.
The chain is deliberately low width and readily solved by ordinary
dynamic programming; the result demonstrates selection-contraction
correctness and the potential to avoid explicit global masks, not
a general subexponential improvement. The committed helper sources
were executed in a JS runtime with their imports supplied directly;
the Node CLI wrapper and Lean correspondence remain unqualified.

## Next work

- Certify quotient projection and nonuniform owner partition in Lean
  against the common marked reference, without changing the current
  uniform theorem.
- Qualify cluster table generation and selection elimination in the
  executable. Use actual incidence positions, including repetitions.
- Evaluate induced scopes, local pattern counts and marker support
  on the 1000-variable fixtures before claiming a practical speedup.
  Incorporate advice variables into structured contraction where
  dependency permits; the present prototype fixes advice first.
- Optimize elimination order and geographic placement together.
  Compare sparse joins and local factor elimination to the explicit
  mask stream and include actual preparation and memory costs.
- Retain the existing uniform operational proof as an independent
  track. Structured contraction has input-dependent complexity
  that has not been shown uniformly subexponential.
