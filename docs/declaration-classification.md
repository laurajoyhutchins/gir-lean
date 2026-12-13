# Mathematical declaration classification

The source inventory has two independent dimensions: the Lean declaration
kind and the mathematical role. Only the second is an editorial judgment.
The blueprint already uses theorem, lemma, proposition and corollary
environments; preserve their semantic labels and `uses` dependencies.

| Role | Convention |
| --- | --- |
| Main theorem | Principal unconditional research claim; public theorem with docstring |
| Theorem | Substantial mathematical result used across the development |
| Proposition | Intermediate standalone result or composition interface |
| Lemma | Supporting fact; use the standard `theorem` command and record the lemma role |
| Corollary | Direct consequence; identify the parent in prose or proof |
| Auxiliary lemma | Local support; retain existing visibility unless dependencies justify changing it |
| Specification | Predicate or formal contract |
| Construction | Data-valued definition; distinguish executable and noncomputable |
| Certificate | Data-valued witness or proof of its required property |
| Structure / instance | Ordinary Lean data and typeclass declarations |

The same proof can be a kernel theorem, a mathematical corollary, and a
public interface. Do not rename declarations merely to encode these roles,
change hypotheses, or manufacture aliases for presentation.

## Inventory and checks

From the root:

    python3 scripts/declaration_inventory.py
    python3 scripts/declaration_inventory.py --json > /tmp/gir-declarations.json
    python3 scripts/declaration_inventory.py --check

The script enumerates source commands in GIR, including the relocated contract and
their paths, lines, written names, modifiers, and role. The small reviewed
role table covers the final acceptance theorem and selected retrieval,
counting, reduction, resource, and specification interfaces. Other proofs
remain unclassified or are marked as auxiliary candidates or syntax-level
lemmas. Private does not imply dispensable. The JSON also records blueprint
environments, labels, linked Lean names and explicit in-environment uses
annotations; these are manuscript edges, not the Lean kernel dependency graph.

The source scan is intentionally approximate: it masks comments and ordinary
strings but does not elaborate Lean, expand macros, reconstruct namespaces,
or enumerate generated declarations. For authoritative dependencies use
Lean elaboration and the existing replay/axiom qualification. Blueprint links
may denote components of a result rather than equivalent statements; do not
infer a role solely from a link. The checker guards the existence, written
kind and visibility of the reviewed interfaces; it cannot prove mathematical
classification or executability. No vendored code is included or restyled.

## First reviewed interfaces

- The headline theorem is `exists_subexponential_countSAT`, supported by
  `theMachine_accepts`. The named machine is a noncomputable witness.
- Exact retrieval and universal model counting are theorems.
- `countWithScheme_nonnegative` and `countWithScheme_toNat_eq_modelCount`
  are corollaries of `countWithScheme_eq_modelCount`.
- `accepts_of_runs`, `wordCounter_compiles_with_polynomial_overhead` and the two raw-input counter
  run interfaces are propositions.
- `ExactOn`, `UniformOn`, `HaltsWithin` and `Accepts` are specifications.
- The conventional ETH consequence is a corollary when its model and
  encoding correspondence has been established; this classification is
  not a claim of a new verified theorem.

Extend the reviewed set when a mathematical interface is genuinely reviewed.
Prefer source-level syntax changes in narrow, kernel-qualified PRs; avoid
bulk keyword or visibility churn and leave the frozen contract unchanged.
