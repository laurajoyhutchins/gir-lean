# Dense-input information obstruction and the sparsification boundary

Status: written mathematical argument, not a Lean-certified theorem. This research note does not change the qualified acceptance theorem or its executable. The aim is to determine whether a direct geographic scheme can replace the sparsification and occurrence-copy prefix.

## Source boundary

Mazor–Pass, [ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/), Sections 2, 3 and 4, uses bounded-degree retrieval and a marked-degree budget charged to occurrences. In this repository, [SchemeValid](../../GIR/Scheme/Validity.lean) separates exactDecode, markers, degreeBudget and advice uniqueness from the concrete placement. [Embedding](../../GIR/Geography/Embedding.lean) allocates one slot per incidence, and [IncidenceBalance](../../GIR/Geography/IncidenceBalance.lean) and [PlacementAdmission](../../GIR/Geography/PlacementAdmission.lean) use the degree-three hypothesis to certify the advice budget. The generic counting identity need not assume degree three, but its current scheme contract is not sufficient to avoid density costs merely by changing the allocator.

## Dense test family

For n >= 3, let F_n contain every positive clause on three distinct variables. It has binom(n,3) clauses, 3 binom(n,3) incidences, and maximum variable occurrence Delta = binom(n-1,2). Its count is 1+n+binom(n,2), because at most two variables may be false. Each clause is indispensable: falsify exactly its three variables. In fact every non-tautological implicate of width at most three over these variables must contain three distinct positive literals: otherwise set its positive variables false and all other variables true, satisfying F_n while falsifying the implicate. Thus an equivalent ordinary width-three CNF on the same variables requires all the original clauses. This is a test family for representation, not a hard family for exact counting.

## Proposed theorem: cross-address advice/degree tradeoff

Consider any valid finite scheme for a formula on n variables, with positive width u. Use the full geographic address of each variable and predicate. Let C be the number of incidences with distinct variable and predicate addresses; Delta the maximum variable incidence multiplicity; kappa the cap in SchemeValid.degreeBudget. Suppose the set of advice values realized by the 2^n Boolean assignments (extended by zero outside the declared range) has cardinality at most 2^a, for a nonnegative integer a. Then

    C <= u*kappa + 4*Delta*a.

Proof:

1. Call an incidence unmarked if the maximum of the sums of its term marker vectors, with initial maximum zero, is zero. Every term is then unmarked because markers are nonnegative. At most u*kappa incidences are not unmarked, by degreeBudget.
2. Choose one unmarked cross-address incidence for each distinct variable that has such an incidence. Let R be the number of chosen variables. Each variable accounts for at most Delta incidences, so C <= u*kappa + Delta*R. This also covers Delta=0.
3. For an unmarked incidence all decoder term variables share the full address of its predicate, by markers and the address length condition. The zero-degree decoder, with the given advice, determines the requested bit using only variables at that address, by exactDecode at any axis (width_pos). The advice constant is a function of the advice alone. No linearity assumption on advice is needed.
4. Independently assign every full address occurring among variables or predicates to either side A or side B with equal probability. For each selected request, the requested variable's address differs from its predicate's address. Hence the probability that its source belongs to B and the predicate belongs to A is 1/4. Averaging gives a partition with at least R/4 such requests (equivalently count 2^(h-2) partitions per request, for h distinct addresses).
5. Fix all variables except the selected B-side variables to zero. If two assignments to those selected variables have equal advice, all of their corresponding A-side decoders see identical advice and identical local variables, and exactness forces equality of the selected bits. Thus the advice map on these assignments is injective. If t requests cross in the chosen direction, 2^t <= 2^a, so t <= a and R <= 4*a. Substitute into step 2.

This argument applies even to an optimally encoded actual advice image, rather than the Cartesian domain of the current implementation. It uses universal exact decoding on all assignments and the sum of per-incidence maximum term degrees, not a bound on actual polynomial degree after cancellation.

## Consequence for the dense family

Let b be the maximum number of variables with any one full address. At most n*(b-1)/2 unordered pairs have identical addresses. At most n*(b-1)*(n-2)/2 triples contain such a pair, by a union bound. Each remaining triple has three distinct addresses, and its predicate can match at most one, so

    C >= 2*binom(n,3) - n*(b-1)*(n-2).

Combined with the tradeoff,

    4*Delta*a + u*kappa >= 2*binom(n,3) - n*(b-1)*(n-2).

For b=o(n) and u*kappa=o(n^3), a >= (1/6-o(1))*n. Per-axis balance with cluster size o(n) implies full-address balance of this kind. The existing width schedule is poly(log log n), so a sublinear cap meets the width-times-cap condition. The three goals of balanced clusters, sublinear advice, and sublinear incidence-based cap cannot all hold for this family under that contract. This does not rule out other counting algorithms, other marked algebras, semantic preprocessing, cancellation-based bounds, or decompositions that restrict the assignment domain.

## Implications for candidate changes

* Deduplicate identical requests (variable ID, predicate address) where the same decoder is reusable. This can reduce materialized storage, but does not remove repeated factors in the marked clause product; the above theorem still applies.
* Replace Cartesian advice enumeration with a certified enumeration of the realized image. This can reduce wasted candidates, but cannot overcome a linear lower bound on the logarithm of that image in the stated regime. Split-advice fibres also need their own certified resource bounds.
* Do not impose Boolean idempotence on marked polynomials: Z=t*x satisfies Z(1,x)^2=Z(1,x) on Boolean x, yet Z(t,x)^2=t^2*x is different from t*x. Changing the marker algebra requires a new reconstruction and cost argument.
* A multilinear representation of the entire Boolean function has degree at most n but can have exponentially many terms. For example prod_i(1-x_i) expands to 2^n terms; a compact factored representation is not by itself an efficient contraction method.

## Immediate safe improvement: density-based bypass

[concreteLeaf_runs_uniform](../../GIR/Complexity/Composition/PolyTConcreteLeafResources.lean) already applies to every valid Input satisfying TerminalSize C, not just outputs of the priority selector. [Normalized.validInput](../../GIR/Complexity/Composition/PolyTDFSLeafAdmission.lean) and [terminal_reduced_rows](../../GIR/SAT/Sparsification/TerminalAdmission.lean) supply two admission obligations. The actual reduction's variable count is the number of literal occurrences, so a normalized width-three formula of literal mass at most C*scheduleScale(n)^4*n already meets the remaining admission bound. [normalize_poly](../../GIR/Complexity/Composition/PolyTSparsificationSyntax.lean) certifies normalization. A direct branch after normalization could call the same concrete leaf, avoiding the priority scan/DFS for every input that passes the density guard. The original DFS remains the fallback. For repeated use inside the DFS, prove that pruning an already-admissible subtree preserves its count and does not increase visit count; this is separate from the easier root bypass.

This is a prospective executable optimization, not an implemented or qualified change. It preserves the original all-input contract and does not require a new geographic construction.

## Research direction: semantic constraint accounting

A truly sparsification-free path must relax at least one premise of the obstruction. Candidate targets are (i) exact decoding only on an explicitly represented and efficiently countable residual domain, (ii) direct factor-level geographic reconstruction rather than independent literal retrieval, or (iii) a different degree/support accounting with a proved reconstruction identity and efficient enumeration. A semantic factor must remain constructible and evaluable within the actual subexponential resource budget; it cannot conceal the original count in an oracle.

A useful first interface is a disjoint residual decomposition with exact count transport, bounded number of residual states, and a physical resource bound for construction and contraction in the original variable dimension. Existing count-sparsification is one implementation. Conditioning on a small set of high-occurrence variables is another special case, but cannot solve arbitrary dense inputs because all n variables can have high occurrence. For a family of clauses with a shared core C, the Boolean identity (AND_i (C OR P_i)) = C OR (AND_i P_i) yields an exact disjoint split on the truth of C. This is the algebraic content of core branching; to replace sparsification, a new decomposition needs a stronger resource bound, not merely new terminology.

## Formalization and integration gates

1. Finite counting certificate for the cross-address tradeoff: count positive-degree incidences, select one witness per variable, prove the directed-cut averaging lemma by finite cardinalities, then construct the advice injection.
2. Instantiate the complete positive triple family and the finite bound above. Keep the statement about the actual advice image and distinguish it from a lower bound on counting complexity.
3. Implement the optional density-based direct branch with a PolyT guard and prove exactness and resource composition using the existing leaf; keep the current fallback.
4. Investigate semantic factor decompositions independently. Require a counterexample-sensitive benchmark suite including dense complete triples, dense stars, arbitrary mixed-polarity formulas and linear-density formulas with skewed degree.
5. Do not remove the sparsification fallback before a new uniform all-input theorem is kernel-qualified under the original acceptance contract.

No source or acceptance declaration is changed by this note. No Lean theorem has been added or checked. The cross-address argument is a written candidate result for independent review.
