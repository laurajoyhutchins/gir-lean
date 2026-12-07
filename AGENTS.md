# GIR proof development

- Preserve the actual counting algorithm, exact theorem statements and finite representation contracts. Never introduce sorry, admit, new axioms, or weakened specifications to satisfy a gate.
- The core currently has no Mathlib dependency. Add a pinned dependency only with a justified import closure and replay.
- Keep executable definitions and correctness/cost statements about the same artifact. Test oracles are never a production fallback.
- Own narrow modules; coordinate changes to shared interfaces and the public root through review. New work needs focused kernel checks and exact source receipts.
- Do not present the result as an ETH refutation until the end-to-end correctness and uniform bit-cost theorems are proved and independently replayed.
- Keep historical receipts distinct from new verification. Preserve upstream source hashes in the migration manifest.
