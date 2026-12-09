# Side-specific sufficient marginal measurements

This experiment extends finite_projected_lattice.md and the single-level
retrieval identity. It is self-contained: no prior research repository,
external calculator, or private artifact is a dependency.

## First-owner projection

Assume the current axis a is first in the ownership order, its cutoff
is zero, and the two geographic labels of the block differ on a.
After setting all later markers to one and t_a to zero, the projected
slot row is zero on the opposite side and equals the original
alternating disjointness hint coefficient H(S,T) on its own side.
This is the rank theorem in finite_projected_lattice.md.

Fix side s (the bit at a). Remove coordinate a from all masks. The
remaining universe has size u-1=2k-1; occupied input masks have size
k-s, hence their complements have size c=k-1+s. Define the actual
side-specific measurements

    h_V = sum_{T on side s, V intersect T=empty} x_{v(T)}.

All indices V are subsets of the remaining universe. Repeated
variables are grouped with positive multiplicities. Unoccupied slots
are absent. For the shortened target mask S', the projected retrieval
row is the alternating sum of h_V for V subset S', |V|<=r.
These natural measurements are sufficient by coefficientwise
reconstruction, rather than merely by a dimension comparison.

## Three structured measurement policies

Prefix (marginal): retain the nonempty-support measurement rows
of sizes zero through r, with integer reconstruction coefficients.

Single-level (single): retain only measurements of size r. For a
lower index U of size j, count the r-subsets of the complement
of each occupied T that extend U. This gives

    sum_{V superset U, |V|=r} h_V = binomial(c-j,r-j) h_U.

The divisor is positive for 0<=j<=r<k. Put

    D = lcm_{j=0}^r binomial(c-j,r-j).

For an r-index V, the scaled decoder coefficient is

    a_V(S') = sum_{j=0}^{|S' intersect V|}
              (-1)^j binomial(|S' intersect V|,j)
              D / binomial(c-j,r-j).

Then D times the projected retrieval row is the integer linear
combination sum_V a_V h_V. At most binomial(2k-1,r) measurements
are needed per side before occupied-support removal.

Reduced (reduced): for r=1 use the integral identity

    sum_{b in remaining universe} h_{ {b} } = c h_empty.

Omit a coordinate (the implementation chooses one with maximum
occupied support, breaking ties by order). If the omitted index is
in S', rewrite the row as

    (1-c) h_empty + sum_{b not in S'} h_{ {b} }.

Otherwise use the original prefix row. This removes one singleton
measurement per side without rational coefficients or scaling.
For r other than one the reduced policy uses the prefix policy.
No claim is made that these are optimal weighted-scope bases.

All three policies first certify the actual occupied-variable
coefficients against the original alternating prefix and then
against the actual quotient-projected row. If the current axis
is not first with zero cutoff, the labels coincide, or the
measurement construction exceeds its preparation caps, the
experimental builder retains its Boolean representation.

## Exact scaled polynomial count

For the single-level policy, each incidence e has a positive
scale D_e; unscaled and refused representations have D_e=1.
Write Z'_e = D_e Z_e in the quotient. A positive literal's
unsatisfied factor becomes D_e-Z'_e, and a negative literal's
becomes Z'_e. A clause factor is

    product_{e in clause} D_e - product_e scaled_unsatisfied_e.

In the signed clause-switch network, the switch's constant-one
branch is replaced by the product of these scales. The product
branch has sign -1, exactly as before. The remote sign rule
is unchanged. Thus the complete contracted polynomial is
scaled by D_global = product_e D_e. The executor divides EVERY
final quotient coefficient by D_global, checking exact
divisibility before the owned observation. This is not a
division of individual off-image decoder candidates.
The deterministic sum-label factors enforce unique genuine
measurement extensions, so the identity applies to the complete
sum. Scales may enlarge integer widths; these costs are not
included in the row-work metric.

## Results

Run:
    node experiments/finite_side_marginals.mjs
    node experiments/finite_mixed_hint_contraction.mjs --marginal-test
    node experiments/finite_mixed_hint_contraction.mjs --marginal-bench

The helper passed 414 construction cases, checking 15,958
occupied rows against the alternating prefix; 4,229 rows had
nonunit scales. Includes full, partial and repeated-variable
blocks at every axis through k=4.

The integrated targeted signed binary-clause fixtures checked 33
quotient polynomials, six scaled runs with nonzero owned values,
and one full six-axis count against exhaustive Boolean counting.
The first fixture gave identical owned value four in all policies;
prefix and reduced peak 96 and work 1952, single-level peak 216
and work 6136 with global scale 46656. Measurement counts were
20,16,16 for prefix,reduced,single respectively. These counts
are per-block measurement rows before shared-label deduplication.

The expanded mixed-policy small-fixture regression passed 270
coefficient comparisons over ten formulas, plus 36 comparisons
on the repeated-variable weighted fixture; basis-refusal regression
also passed. These are additional to the targeted marginal test.

Full occupied blocks, first owner zero cutoff, positive unary
predicates: the following are candidate peak upper bounds for
the tested greedy plans, not measured table sizes or lower bounds.

| k | r | slots | Boolean | Integer basis | Prefix | Reduced | Single-level |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 20 | 1024 | 548800 | 6761216 | 2640000 | 9680832 |
| 4 | 0 | 70 | 68719476736 | 2520 | 2520 | 2520 | 2520 |
| 4 | 1 | 70 | 34359738368 | 350127916500501135360 | 73028170747478016 | 324259173170675712 | 54043195528445952 |
| 4 | 2 | 70 | 268435456 | 467722263656492968181760 | 1099671838110976950976618308694966272 | 1099671838110976950976618308694966272 | 2979734202451370682734371405824 |

At k=4,r=1 the single-level representation has 14 forms rather
than 16, and maximum scalar label domain 21 rather than 36.
It is far better than the arbitrary integer basis but still
worse than direct Boolean substitution on this fixture.
At k=4,r=2 even the natural marginal policies have enormous
overlapping dependencies. No dense execution was attempted
for these width estimates. At r=0 all structured policies
recover the previously observed two shared side sums.

## Qualification and next direction

All reported tests executed the committed JavaScript function
bodies in the JS runtime with imported functions supplied directly.
Native Node CLI, Lean kernel qualification, actual memory/time
measurements, and the hard 1000-variable target remain open.
The experimental seven-policy planner retains the cheaper options;
the qualified scheduled fallback is still not implemented.

The relevant reusable approach is sufficient original
measurements plus explicit residual reconstruction, not
an arbitrary minimum-rank factorization. However even
natural marginal labels have strongly correlated attainable
values. Next represent their JOINT image with multiplicities
using a frontier recurrence. Merge identical remaining-response
signatures only when they are certified to have the same
continuation, and retain signed weights. Independent Cartesian
marginal domains overcount possible states. The challenge is
to exploit correlations without materializing the original
Boolean cube, while preserving the compact scheduled hint
interface and its separate uniform resource guarantee.
