# count-preserving bounded-occurrence reduction

Status: open proof obligation. This work packet states the required result; it is not a theorem or evidence that the milestone is complete.

## Mathematical scope

Prove the directed implication cycle forces all copies equal, the occurrence numbering is a bijection with literal positions, and reduced satisfying assignments correspond exactly to satisfying assignments on used variables. Restore the factor 2^unused, derive degree ≤3, width ≤3 and linear size overhead in the occurrence count, handle duplicates, tautologies and empty clauses explicitly. Own GIR/SAT; no counting or scheme imports. Named exact reduction theorem and finite edge-case fixtures required.

## Acceptance gate

- Review the exact mathematical statement and dependency hypotheses before changing shared interfaces.
- Implement the named result on the actual executable definitions, preserving full multiplicities and signed arithmetic.
- All new declarations must pass pinned Lean kernel replay; record exact revision, commands and transitive axiom dependencies. No sorry, admit, unauthorized axioms, or weaker surrogate.
- Include focused independent regression or differential fixtures where useful; finite fixtures alone cannot close the milestone.
- Integrate narrower lemma PRs into this branch; merge the milestone only when its mathematical acceptance result and all declared dependencies are qualified.
