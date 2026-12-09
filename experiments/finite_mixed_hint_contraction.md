# Mixed compact-hint and Boolean contraction

Experimental extension of finite_hierarchical_contraction.md.
The current scheduled Lean engine is unchanged. This is a finite
algebraic reference and planning experiment, not an operational
subexponential complexity theorem.

## Representations

For each occupied block, and for a fixed owner axis and its quotient,
choose one of three representations:

1. Boolean: substitute the actual disjointness hints into the decoder,
   project into the ownership quotient, merge coefficients by original
   Boolean variable, remove exact zero terms.
2. Hint: retain deterministic finite-domain integer hint labels. Each
   prefix hint is a sum of Boolean slots disjoint from its index.
   Group repeated occurrences of a variable into a positive integer
   multiplicity. Reconstruct the original alternating hint sum in the
   projected decoder; retain the direct terms.
3. Projected: first substitute and cancel as in Boolean mode. Group
   variables having identical nonzero projected polynomial coefficients.
   For a group G with common coefficient q, replace sum_{v in G} q*x_v
   by q*z_G, where z_G=sum_{v in G} x_v. This introduces a compact
   scalar after cancellation, rather than retaining the original hint
   packet unchanged.

A scalar sum label is represented by a chain of deterministic factors

    [z_i = z_(i-1) + w_i*x_i].

The first term can simply use the original bit with its multiplier.
Every intermediate sum has the exact reachable scalar domain for its
prefix, obtained by a finite subset-sum recurrence. Repeated variables
are grouped before creating the chain, so these prefixes use distinct
original bits. Identical sorted weighted prefixes can share a single
label and constraint across different blocks, hints and projected groups.
Each original assignment uniquely extends to every such label. Conversely
every assignment satisfying the constraints is its unique extension.
This proves exact elimination of the sum labels without changing
multiplicity. It remains true when multiple labels have correlated
values; the equality constraints enforce the correlations.

The local/remote split and signed clause-switch factors use the
previous quotient identities. A projected group may have Boolean
support in several clusters; the fine-grained mixed network does not
pretend that such a group is a local cluster factor. This distinction
is important for complexity. The mixed reference works globally and
does not automatically inherit the scheduled packet-size bound.

## Weighted plan certificate

Every variable has an explicit finite domain. For a scope S let
Q(S)=product_{v in S}|Dom(v)|, computed exactly with BigInt.
Choose the next eliminated variable by minimum incident union
cardinality, with deterministic variable-index tie breaking.
For a bucket with f incident factors and union scope S, bound the
compatible join candidates and subsequent projection visits by f Q(S).
Add initial factor evaluation counts. This is a conservative row
candidate metric; it does not charge planning, hashing/index building,
coefficient widths, polynomial operations, allocation or simultaneously
live factors. The final scalar product also has an arithmetic cost.

Replay the elimination order to check its initial, peak and work
certificate. Apply explicit candidate and work caps before evaluating
tables. During evaluation use indexed joins on shared mixed-radix
domain keys, signed coefficient summation, and table-term/work caps.
These are not a bound on total memory or transient polynomial products.

The bounded chooser compares homogeneous Boolean, hint and projected
plans, then tries per-block representation changes from the best plan.
It prefers a plan meeting the specified candidate/work budget, then
minimizes the certified row metric and peak. This is a finite heuristic,
not a global optimum or a guarantee of success. The trial budget
limits the number of plans, not the total cost of planning. A refusal
does not trigger the scheduled Lean fallback yet.

## Exact tests

    node experiments/finite_mixed_hint_contraction.mjs 1 1
    node experiments/finite_mixed_hint_contraction.mjs 2 2
    node experiments/finite_mixed_hint_contraction.mjs 3 12
    node experiments/finite_mixed_hint_contraction.mjs --weighted
    node experiments/finite_mixed_hint_contraction.mjs --dense 4

The first 12 fixtures performed 190 coefficientwise comparisons with
the independent original alternating-prefix oracle, using Boolean,
hint, projected, threshold-mixed and selected policies. There were
40 comparison runs with remote terms, 24 with nonbinary domains,
eight with actual Boolean/hint mixing, and four axis choices favoring
non-Boolean policies. Each fixture's full owned sum agreed with
exhaustive model counting. The extra weighted repeated-variable
fixture (six occupied slots, three distinct variables, r=1) added
20 coefficientwise comparisons and four nonbinary-domain runs.
The test bodies were executed in the JS runtime with imports
supplied directly. The initial larger test batch timed out before
commit; the smaller batches above completed. No native Node CLI
or Lean verification was performed.

For the original two full weight-two blocks (before adding a singleton
in the test), selected axis order 3,2,1,0 and uniform cutoff six:

| Axis | Boolean candidate peak | Raw hint peak | Projected peak | Selected policy |
|---|---:|---:|---:|---|
| 3 | 32 | 2240 | 24 | projected |
| 2 | 128 | 2240 | 72 | projected |
| 1 | 128 | 2240 | 128 | Boolean |
| 0 | 128 | 2240 | 128 | Boolean |

The raw compact hint was worse here: its decoder constraints increase
dependencies. Grouping after cancellation achieves a genuine decrease.
The plan numbers are exact candidate upper bounds, not measured
execution time.

## Dense retrieval-block experiment

Construct one fully occupied constant-weight block with k=4, u=8,
r=0, 70 distinct variables, and one positive unary predicate per slot.
The two endpoint labels differ in every coordinate. Use axis zero
first, cutoff zero on it, and large cutoffs on all later axes to
cover the degree. Compute ONLY the first owned contribution.

Under this projection, the original hint is the sum of all slots.
The surviving direct terms cancel exactly the variables on the
opposite side of the current axis. Each projected row becomes
the sum of the 35 variables on its own side, shared by all predicates
on that side. The independently computed owned contribution is

    [sum_{j=0}^{35} binomial(35,j) j^35]^2.

It is a 117-digit integer. It is NOT the model count of the formula
(which is one); later owned contributions would cancel the excess.
The experiment verifies the projected mode against this binomial
sum without enumerating 2^70 assignments.

| Metric | Boolean | Raw hint | Projected shared sums |
|---|---:|---:|---:|
| Peak candidate rows | 68719476736 | 124416612630528 | 2520 |
| Certified row-work metric | 19104014532748 | 8810565247081478 | 204296 |

Only the projected plan was executed: 67,332 initial row evaluations,
9,928 compatible pairs multiplied, peak stored factor rows 71,
peak terms per factor 71, 208 variables eliminated. This is a
deliberately favorable structured retrieval block, not a performance
result on arbitrary CNFs or a completed 70-variable GIR count.
The 1,000-variable synthetic hard-fixture width sweep and actual
scheduled compact packet interface remain open.

## Next

Generalize projected grouping to shared linear forms spanning
multiple coefficient classes, preserve partial hints at cluster cuts,
and find a bounded planning procedure that admits mixed networks
without compromising the original uniform guarantee. Add an adaptive
execution/fallback theorem and qualify the sum-label extension,
weighted-domain elimination and quotient observations in Lean.
