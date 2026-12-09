# Joint advice-selection contraction and interface width

This experiment extends finite_structured_contraction.md. It does not
change the scheduled Lean counting engine or certify its bit cost.
The written interface bound is for occupied swap-block retrieval,
not for an arbitrary scheme whose lambda_e could depend on all advice.

## Exact unified contraction

Fix an axis a, its cutoff kappa_a and an ownership order. Work in
the quotient marker algebra of the preceding experiment. Each occupied
swap block b has two labels l_a,r_a, possibly equal. Both its variable
and predicate addresses on axis a are among these labels. Its
retrieval constant depends only on that block's full advice.

For distinct labels, introduce two finite-domain interface variables
L_b,R_b representing the two partial hint vectors, and substitute

    h_b = L_b + R_b

wherever a decoder uses the full hint vector. A cluster factor enforces
the value of its own side from its assignment. If the labels coincide,
compute the entire hint vector from the local assignment instead of
introducing an external variable. This is legitimate even if a
variable appears in multiple slots or both sides: the local sum uses
the appropriate multiplicities, not independent copies of the bit.
Each remote selection bit J_e is shared by the predicate cluster
and the target variable cluster. No bit is needed for a structurally
zero remote row.

Let F_s be the local assignment sum of the corresponding predicate
expansion factors, selected remote factors, and side-hint indicators.
Its scope consists of the interface variables incident to cluster s.
Then the owned contribution, summed over all full advice and split
advice, is exactly

    observe_a( sum_{L,R,J} product_s F_s ).

For each global assignment every partial hint label is uniquely
determined. The reconstructed full hint is its actual hint, so this
sum eliminates advice with the same multiplicity as the original
reference. Conversely every admitted combination has the genuine
local side hints. The selection expansion and quotient ring
homomorphism preserve all signed coefficients needed by ownership.
Finite distributivity therefore proves the unified contraction.

This proof does not require independence or small factor scopes.
An exact contraction can nevertheless take exponential time.

## Cut frontier theorem

For a set S of clusters, let I(S) be the interface variables that
occur in at least one factor in S and at least one factor outside S.
In the two-label hint representation these are precisely the
crossing-edge interfaces. The partial contraction for S sums all
variables internal to S, leaving a factor on I(S).

Write A(S) for the product of the domain cardinalities of the
partial hint labels on this frontier and m(S) for its number of
selection bits. Its nonzero row count is bounded by

    W(S) = A(S) sum_{j=0}^{min(m(S),kappa_a)} binomial(m(S),j).

We may discard any frontier pattern of weight >kappa_a:
no extension can have an admissible global selection weight.
This is safe even if the selected remote factors are not yet
multiplied in S. Each such discarded extension is zero in the final
current-axis quotient. Use this restriction in all initial tables,
joins and projected tables.

For merging two disjoint parts S,T, join their factors on the union
I(S) union I(T), retaining shared variables needed by outside
factors and summing the others. The union frontier has an analogous
bound, using each shared interface variable once. The result is
the partial contraction for S union T. Induction over a binary
contraction tree proves correctness. Count each union-label candidate
once when enumerating compatible row pairs; a nested scan over all
pairs of stored rows can instead be much more expensive. A cut-row
bound by itself does not bound that scan cost or polynomial work.

## Scheduled worst-case enumeration guarantee

Suppose the actual scheduled construction has a full-hint packet
budget of B<=delta*n bits, and uses the same coordinate bounds for
both partial hint vectors. Then the product of all crossing-side
domain cardinalities, across the entire axis, is at most 2^(2B).
Every frontier and every union of two frontiers is a subset of
these interface variables. With M incidences, define

    D0 = sum_{j=0}^{min(M,kappa_a)} binomial(M,j).

Thus every table and compatible join-label domain has at most

    W_global = 2^(2B) D0

candidate rows. This is independent of cluster-graph treewidth
and of contraction order. For the standard uniform cutoff and
M<=3n it is bounded by 2^[(2delta+3H2(delta))*n].
Initial table generation may enumerate at most 2^L_c assignments
for each local label candidate. There are at most g initial
tables and g-1 binary merges per axis. With a union-label iterator
that visits each compatible candidate once, a conservative
candidate/assignment-visit envelope is

    u [g 2^L_c + (g-1)] W_global.

At fixed parameters the cluster size bound L_c<=n/g+C recovers
the same exponential rate as the blueprint's explicit nested
enumeration, 2delta+3H2(delta)+1/g. This is a guarantee for the
specified finite candidate enumeration, not a smaller uniform
rate, a guaranteed practical speedup, or a machine-time theorem.
A smaller actual cut frontier can improve it for particular
instances. A tagged witness representation may be much larger
than the scheduled packet bound; use actual hint coordinates
when applying this theorem.

Quotient support has the dense ceiling
(kappa_a+1) times the product of (kappa_b+2) over earlier axes;
it is also at most (M+1)^u on these partial products. At fixed
parameters this is polynomial in M. The mass inequalities of
the complexity blueprint extend to partial contractions:
count at most 2^n assignment choices, 2^(2B) partial labels,
D0 selected masks, and at most 2^m Q^M mass per product, where
Q can conservatively be 1+2^(k+2)L0 to allow sums of two
independently proposed partial hints. This gives a bit-length
envelope, not an implementation-level arithmetic certificate.
Fixed-parameter table arithmetic, compatible joins, addressing,
allocation and the actual schedule must all be qualified before
claiming total complexity. The existing signed polynomial and
selection correctness arguments remain independent obligations.

## Finite interface diagnostic

For small finite instances the prototype constructs the occupied
blocks using the existing cyclic variable ordering and three
predicate placement options: type-cyclic (original), plurality
of incident variable colors on each axis, and cyclic spread.
The two alternatives are finite experiments, not proven
replacements for the scheduled pair-load theorem.

Instead of explicitly constructing vector hint images, the
reference uses a tagged representation: one Boolean variable
for each distinct global variable appearing in a crossing
block. All occurrences of that tag across interfaces refer
to the same bit. Its own cluster's assignment is forced to
match it. Every complete assignment has exactly one tag
tuple, and its hint sums can be reconstructed exactly. The
tag can occur in several factors but all its associated
edges form a star centered on its home cluster. For any cut,
the tag is live exactly when at least one of those edges
crosses the cut. Deduplicate tags on the frontier and join;
do not multiply copies of the same bit. Internal-block
advice is computed locally. Own-cluster tags fix the
corresponding assignment bits, reducing table generation
enumeration by their number.

The diagnostic returns exact integer cardinality ceilings
for initial tables, output frontiers, join frontiers and
local assignment generation. Greedily merge adjacent parts
with minimum compatible join-domain bound, then minimum
output bound, then deterministic index tie break. This is
not an optimal-width algorithm. Its merge tree can be
replayed and checked.

### 1,000-variable fixture, seed 42

The following entries use axis 0 and k=1,r=0, with marker
cutoff zero in every case. They are log2 upper bounds for
candidate counts in this tagged interface representation,
NOT lower bounds on actual sparse tables or all possible
contraction algorithms.

| clusters | placement | initial rows | local assignment visits | peak output rows | peak join labels |
|---:|---|---:|---:|---:|---:|
| 32 | type | 968 | 1000 | 968 | 968 |
| 32 | plurality | 104 | 107.72 | 663 | 775 |
| 32 | spread | 124 | 125.06 | 840 | 916 |
| 64 | type | 984 | 1000 | 984 | 984 |
| 64 | plurality | 58 | 60.94 | 668 | 784 |
| 64 | spread | 64 | 68.12 | 805 | 885 |

Axis 1 for g=64 plurality gives 60 initial, 62.87 local work,
653 peak output and 768 peak join. We additionally evaluated
g=32,k=2,r=1 on all four axes and all three placements.
The results show a real placement pathology: type-cyclic
placement yields a star centered at one predicate color.
A star has ordinary treewidth one as a cluster graph, but
its central factor can have an enormous weighted scope.
Plurality lowers the largest initial table substantially;
the greedy merge still gives very large bounds. These
numbers do not establish that smaller actual sparse
contractions are impossible.

## Reproduction and qualification

    node experiments/finite_interface_width.mjs --test
    node experiments/finite_interface_width.mjs 1000 42
    node experiments/finite_unified_contraction.mjs

The interface helper passed 236 axis-plan replay tests over
60 finite ring fixtures and three synthetic path-plan checks.
The 1000-variable diagnostics above used the committed
function bodies for nine configurations and all their axes.
The unified prototype actually constructs local Boolean-tag
and selection tables in the quotient, evaluates the original
occupied-block advice constants from those tags, and eliminates
the shared variables. It matched exhaustive model counts on
100 small bounded-occurrence formulas across 300 owned axes.
128 tested axes had repeated tags across edges; only five
had structurally nonzero remote selections, so further
targeted mixed tests are warranted. Empty clauses return zero.
The unified prototype uses generic sparse factor elimination,
not the certified binary cluster merge-plan iterator.
All tests were run in a JS runtime with committed imported
function bodies supplied directly. No Node CLI or Lean
qualification, timed large count, or operational memory
measurement was performed.

## Next research direction

Avoid treating an entire cluster factor as atomic. Factorize
local advice constraints and predicate factors before summing
the local Boolean variables; this can avoid enormous initial
tables even when a coarse cluster has high interface degree.
Use a mixed variable-elimination order and charge the actual
integer domain cardinalities and quotient support. In parallel,
formalize the cut frontier theorem for actual hint labels and
construct a compatible-label join iterator. This gives a
uniform enumeration envelope while permitting finer-grained
input-dependent savings; it does not establish a uniformly
small unweighted treewidth or a lower exponential rate.
