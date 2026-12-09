# exact global assignment contraction and remote expansion

Status: mathematical scope implemented and individually qualified; cumulative milestone replay remains required.

## Mathematical scope

Starting from GenericExpansion and GenericLocality, prove the global assignment ↔ Cartesian tuple bijection with exact multiplicities, including empty clusters; prove locality of all factors and checks using SchemeValid. Define the marked reference polynomial and prove the selected remote-incidence expansion coefficientwise, with correct clause signs and constant terms. Connect the actual schemeContract to global assignment sums, not just evaluation at one. Own generic Counting; no concrete GIR imports. Secondary dependency: #3's executable enumeration correspondence when summing advice.

## Acceptance gate

- Review the exact mathematical statement and dependency hypotheses before changing shared interfaces.
- Implement the named result on the actual executable definitions, preserving full multiplicities and signed arithmetic.
- All new declarations must pass pinned Lean kernel replay; record exact revision, commands and transitive axiom dependencies. No sorry, admit, unauthorized axioms, or weaker surrogate.
- Include focused independent regression or differential fixtures where useful; finite fixtures alone cannot close the milestone.
- Integrate narrower lemma PRs into this branch; merge the milestone only when its mathematical acceptance result and all declared dependencies are qualified.

## Qualified proof inventory

| Obligation | Actual theorem(s) | Child PR |
| --- | --- | --- |
| Exact global assignment multiplicity | `ClusterEnumeration.joinedAssignments_perm_globalWords` | #14 |
| Bounded local dependence and contraction | `checkedClusterFactor_eq_of_clusterAgree`, `clusterAssignmentProduct_eq_globalChecked`, `schemeContract_eq_globalAssignmentSum` | #21 |
| Exact passing advice pair and elimination | `SchemeValid.uniqueAcceptedAdvicePair`, `schemeContract_sum_advice_eq_genuineAssignmentSum` | #21 |
| Marked reference and signed clause expansion | `MarkedExpansion.schemeMarkedClause_equiv_sum_selectedClauses` | #24 |
| Width-safe selected remote separation | `MarkedExpansion.selectedClause_equiv_local_mul_remote` | #25 |
| Occurrence-preserving whole-input expansion | `MarkedExpansion.markedReference_equiv_sum_globalUnchecked` | #28 |

The final expansion is a `PolyEq` on the actual marked reference and the sum of `globalUnchecked` over `words s.incidences.length`, under `SchemeValid` and an in-range axis. The sum is over occurrences, not a set of distinct incidences. Ownership and low-weight truncation are separate #5 obligations. All these exponential expansion lists are proof specifications, not executable fallbacks.

## Qualification receipts

- #14: run 47880971230, head `e096efe97db4dc7f9e2ddd1f094ba937247408cb`.
- #21: run 47883487438, head `d668b8ef35487ed04921725a6a1c034f42d81af1`.
- #24: run 47882414426, head `1b3f3e7a7ce581cc82e2127e1e051366c99844e7`.
- #25: run 47884335433, head `f2613e13727c10cba7df9e228c7482e94a065e17`.
- #28: run 47890235915, job 146878209821, head `77aac258db3b3733bd38e8b07f44fb2808df81ae`. 54 module checks, 514 printed axiom checks. The final expansion depends on `propext`, `Classical.choice`, `Quot.sound` only. No sorryAx or invalid index diagnostics.

Replay with pinned Lean 4.34.1: `lake build` and `bash scripts/check.sh` (the latter explicitly checks every proof module in dependency order). Independent exact-integer experiments: `python3 experiments/marked_clause_expansion.py` and `python3 experiments/whole_input_expansion.py`. The latter tested 2,000 formulas and 54,023 selections. Local mutation checks rejected reversed selected signs, omission of the empty-selection constant, omission of the last cluster and dropped incidence traversal.

#3's executable enumeration correspondence is already merged into main. #9 still needs to compose the ownership, truncation, enumeration and count correctness results; this milestone makes no claim of exact end-to-end model counting or subexponential time.

## Semantic naming migration

The canonical theorem names in the inventory describe their mathematical conclusions. The old names remain compatibility abbreviations of the same proved declarations for #9 and other active branches. No theorem statement or runtime definition changed. Repository-wide conventions, shared finite sums, and environment axiom qualification are owned by upstream #37.

## Integration receipts

The semantic-name review child #55 passed kernel and blueprint checks at `6776a3855cb823e758574e69019e1c173f15f862`. The milestone with #4 integrated passed kernel run 47898018650 and blueprint run 47898018987 at `19b23e0ee9bb715487cad6ab56678324223c4c11`. The subsequent combined ownership/contraction candidate requires its own replay.
