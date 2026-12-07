# Proof milestone dependency graph

The GitHub base branch is the primary parent. Additional mathematical prerequisites are explicit below; they must be incorporated and checked before convergence milestones can merge. A draft milestone is an integration branch with an acceptance specification, not a verified theorem. Small lemma PRs target the relevant milestone branch. Preserve separate proof lanes and do not introduce unproved axioms or substitute test oracles.

| PR | Primary parent | Additional prerequisites | Deliverable |
|---|---|---|---|
| #1 | main | none | Independent mathematical architecture and executable scheme (merged) |
| #3 | main | #1 | Exact advice enumeration and decoder injectivity |
| #4 | #3 | none | Constructive SchemeValid certification |
| #5 | main | #1 | Coefficient ownership and truncation |
| #6 | main | #1 | Global assignment contraction and remote expansion |
| #7 | main | #1 | Counting-preserving occurrence reduction |
| #8 | main | #1 | Operational cost bounds and uniform schedule; final application depends on qualified computation |
| #9 | #6 | #3, #5 | Universal exact counting for every valid scheme |
| #10 | #7 | none | Disjoint counting sparsification |
| #11 | #9 | #4 | Total exact bounded-occurrence executable |
| final | #11 | #8, #10 | One deterministic executable, exact count and uniform worst-case bit cost |

The separate blueprint PR #2 is exposition and dependency documentation; it is not a mathematical proof prerequisite.

Integration rule: use merge commits to preserve stacked ancestry, retarget children only after parent integration, and independently qualify the combined exact head. If a secondary dependency is not ready, the convergence PR remains draft even if its own tests pass. Workers should receive one small statement, not the entire milestone.
