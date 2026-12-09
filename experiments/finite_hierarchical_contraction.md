# Fine-grained hierarchical contraction

This independent experiment follows the shared-interface and ownership
quotient work. It is not a modification of the scheduled Lean engine,
a machine-time certificate, or a general practical #SAT result.

## Project and cancel before factor construction

For a fixed axis and ownership order, apply the quotient homomorphism
to each retrieval row before building factors. Substitute the actual
linear advice map into the marked retrieval constant. Use a single
Boolean witness variable x_v for each original variable across all
blocks, including any repeated occurrences. Collect the signed
polynomial coefficients of each x_v and delete zero coefficients.
This preserves the common marked reference coefficientwise after
projection: linearity and the ring homomorphism justify both operations.
It does not require that the actual marked retrieval equal x_v away
from t=1.

In particular, direct reads whose projected exponent is zero may cancel
advice terms exactly. The result is a sum of linear Boolean terms
with quotient-polynomial coefficients. Split the row into L (current
axis exponent zero) and R (current axis exponent one, retaining the
marker). At cutoff zero the latter is zero.

The witness substitution eliminates explicit advice-domain enumeration,
but can lose the compactness of the scheduled hint encoding. The
global packet-size enumeration bound from finite_interface_width.md
does NOT automatically apply to this substituted Boolean factor graph.

## Two fine-grained representations

Direct mode materializes a factor per clause, using its projected
retrieval rows. It enumerates only the union of their surviving Boolean
supports, not an entire geographic cluster.

Split mode retains separate literal and remote factors. Introduce
one Boolean switch b_i per clause to select the constant-one term
(b_i=0) or the negative product of unsatisfied literals (b_i=1).
A unary factor contributes +1 or -1 accordingly. Introduce one
selection bit j_e for every nonzero projected remote row.

For positive literals use U(L)=1-L and V(R)=-R; for negative
literals use U(L)=L and V(R)=R. The local literal factor is

    b=0,j=0 : 1
    b=0,j=1 : 0
    b=1,j=0 : U(L)
    b=1,j=1 : 1.

The remote factor is 1 at j=0 and V(R) at j=1. If R is zero,
omit j and use only the j=0 local case. Summing j for b=1 yields
U(L)+V(R); for b=0 only one term contributes. Summing b including
its unary sign yields exactly the CNF clause polynomial. The current
axis marker occurs only in R, never a second external factor.
An empty clause contributes 1-1=0. An unused original variable
gets a unit unary factor so that both assignments contribute.

These factorizations are exact for the projected polynomial.
Performing an owned observation only at the end is essential.
Factors can be grouped within clusters and partially contracted,
but the implementation presently uses a global mixed Boolean/
auxiliary elimination order. It is a first fine-grained
hierarchical component, not a completed multilevel scheduler.

## Plan and execution

Use the primal graph of factor scopes. Greedy minimum degree
eliminates one variable and fills its remaining neighbor set.
The maximum union scope w is an upper bound of 2^w on candidate
rows for this plan, before polynomial support and sparsity.
The sum of these powers is a dense bucket-enumeration metric,
not a bound on total bit time. Replay the recorded order to
check the scopes independently of the greedy decision.

The executor joins factors by hashing the shared Boolean key
instead of scanning all incompatible row pairs. It then sums
the eliminated variable in the quotient ring, omitting zero
entries. All coefficient calculations use BigInt. Table scope,
stored rows, total terms per table and row-evaluation/matched-pair
counts have refusal caps. These do not constitute a complete
memory limit or account for all polynomial multiplication
temporaries, planning overhead, coefficient width, allocation
or accumulated live factors.

A uniformly safe adaptive algorithm should keep the already
qualified counting path as fallback, and admit a fine-grained
plan only when its resource certificate is within an explicit
budget. This experiment implements neither that integration
nor its machine-cost qualification. The alternative tag encoding
must not be assumed to inherit the scheduled advice bound.
A future hierarchy should retain actual compact hint labels
where substitution increases scope.

## Correctness experiments

    node experiments/finite_hierarchical_contraction.mjs

Executed the function bodies with imported committed functions
supplied directly in a JavaScript runtime. The independent oracle
uses the original alternating disjointness-prefix sum, not the
closed-form row coefficient used by the factor builder. Compare
every coefficient of the quotient polynomial, not just the owned
scalar. The sum of owned observations is also checked against
exhaustive Boolean counting.

- 80 small formulas; 280 owned axes; 560 coefficient comparisons
  across direct and split modes.
- 40 targeted fixtures contain two occupied blocks with all six
  weight-two masks on four axes, repeated variables across the
  blocks, and signed unary predicates. These force nonzero remote
  reads at distance two. The remaining fixtures use bounded
  occurrence CNFs and three placement strategies.
- 160 axes exercised nonzero projected remote terms; 120 later
  owner axes had nonzero owned observations.
- Largest observed factor table contained 95 nonzero rows.
- Every generated elimination order was replayed and checked.

## 1,000-variable synthetic diagnostic

    node experiments/finite_hierarchical_contraction.mjs --benchmark 1000

Two regular three-permutation signed CNFs, seeds 42 and 123.
Plurality predicate placement, g in {32,64,128}, k=1,r=0;
cutoff zero. Axis 0; min-degree elimination. All three cluster
counts yield the same results within each seed.

| Seed | Direct initial scope | Direct peak scope | Split initial scope | Split peak scope | Original CNF peak |
|---:|---:|---:|---:|---:|---:|
| 42 | 3 | 428 | 2 | 412 | 428 |
| 123 | 3 | 436 | 2 | 421 | 436 |

These are candidate-scope upper bounds for the particular
plans, not treewidth lower bounds or actual sparse table sizes.
With zero marker degree the projected direct representation
reduces to the original CNF factors, hence its matching
scope result. The split representation is a signed auxiliary
factorization of the same function, not evidence of a new
worst-case #SAT algorithm. The previous atomic-cluster
candidate bound on seed 42, g=64, axis 0 was 2^58 initial
rows and 2^784 join labels. The initial scope bottleneck
has been removed, but the remaining greedy peak is far
above the practical budget. No large dense table was built.

## Exact count at target size on an easy structure

    node experiments/finite_hierarchical_contraction.mjs --chain 1000

Positive binary clauses (x_i OR x_{i+1}), i=1..999.
The count is F_1002, a 210-digit integer, independently
computed by the Fibonacci recurrence. Both modes returned
that count, summing both owned axes. Cutoff zero and
plurality placement with g=64,k=1,r=0.

| Per-axis counter | Direct | Split |
|---|---:|---:|
| Maximum planned scope | 2 | 2 |
| Initial nonzero rows (total) | 2997 | 7992 |
| Peak nonzero rows per factor | 3 | 3 |
| Initial row evaluations | 3996 | 9990 |
| Compatible row pairs multiplied | 2994 | 7988 |
| Variables eliminated | 1000 | 1999 |

These are actual counters, not measured wall time, memory,
or hard-instance performance. The second axis can be
omitted by an additional first-axis coverage certificate,
but was deliberately executed in the test. The chain is
readily solved by ordinary dynamic programming.

## Next priorities

Implement a mixed compact-hint/Boolean interface rather than
substituting all advice into witnesses. Partition local
factor elimination from global interface contraction, admit
only plans with explicit work bounds, and use the scheduled
path on refusal. Investigate graph-aware elimination and
placement on less structured benchmark families. Keep the
uniform operational proof independent. Node CLI and Lean
qualification remain outstanding.
