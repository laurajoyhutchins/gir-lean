# exhaustive coefficient ownership and truncation

Status: open proof obligation. This work packet states the required result; it is not a theorem or evidence that the milestone is complete.

## Mathematical scope

Prove the first-low-coordinate partition for finite exponent vectors under the total degree budget. Establish existence, unique least qualifying coordinate, disjoint coefficient filters, and exact signed sum recovery. Show remote selections larger than the cutoff have no coefficient owned by that axis, using actual binary markers and degree propagation; prove no cancellation assumption. Own generic Algebra and the degree/truncation counting boundary. No dependency on the concrete retrieval construction.

## Acceptance gate

- Review the exact mathematical statement and dependency hypotheses before changing shared interfaces.
- Implement the named result on the actual executable definitions, preserving full multiplicities and signed arithmetic.
- All new declarations must pass pinned Lean kernel replay; record exact revision, commands and transitive axiom dependencies. No sorry, admit, unauthorized axioms, or weaker surrogate.
- Include focused independent regression or differential fixtures where useful; finite fixtures alone cannot close the milestone.
- Integrate narrower lemma PRs into this branch; merge the milestone only when its mathematical acceptance result and all declared dependencies are qualified.
