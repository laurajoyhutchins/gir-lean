# exact global assignment contraction and remote expansion

Status: open proof obligation. This work packet states the required result; it is not a theorem or evidence that the milestone is complete.

## Mathematical scope

Starting from GenericExpansion and GenericLocality, prove the global assignment ↔ Cartesian tuple bijection with exact multiplicities, including empty clusters; prove locality of all factors and checks using SchemeValid. Define the marked reference polynomial and prove the selected remote-incidence expansion coefficientwise, with correct clause signs and constant terms. Connect the actual schemeContract to global assignment sums, not just evaluation at one. Own generic Counting; no concrete GIR imports. Secondary dependency: #3's executable enumeration correspondence when summing advice.

## Acceptance gate

- Review the exact mathematical statement and dependency hypotheses before changing shared interfaces.
- Implement the named result on the actual executable definitions, preserving full multiplicities and signed arithmetic.
- All new declarations must pass pinned Lean kernel replay; record exact revision, commands and transitive axiom dependencies. No sorry, admit, unauthorized axioms, or weaker surrogate.
- Include focused independent regression or differential fixtures where useful; finite fixtures alone cannot close the milestone.
- Integrate narrower lemma PRs into this branch; merge the milestone only when its mathematical acceptance result and all declared dependencies are qualified.
