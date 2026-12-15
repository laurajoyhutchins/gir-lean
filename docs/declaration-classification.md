# Mathematical declaration classification

The elaborated inventory has two independent dimensions: the Lean declaration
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

From the root, after building the current Lean modules:

    python3 scripts/declaration_inventory.py
    python3 scripts/declaration_inventory.py --json > /tmp/gir-declarations.json
    python3 scripts/declaration_inventory.py --check

The script consumes the canonical statement inventory from Lean's imported
environment. Module ownership, fully qualified names, kernel declaration
kinds, visibility and elaborated types are emitted by Lean. Generated
declarations are included; source commands and declaration counts are not
interchangeable. The JSON includes the revision and dirty-state metadata
from the canonical exporter.

The small reviewed role table remains editorial metadata. Roles are resolved
within the owning module; missing, private, ambiguous or wrong-kind
declarations fail the reviewed-role check. Other proofs remain unclassified
or auxiliary candidates. Private does not imply dispensable. The JSON also
records blueprint environments, labels, linked Lean names and manuscript
uses annotations; these are not the Lean dependency graph.

Hosted targeted checks validate reviewed roles in affected compiled modules using the same Lake build as mathematical verification. Full and incremental qualification validate all reviewed roles against the replay environment as part of the declaration-link obligation. There is no independent inventory build or Python-only source classification workflow.

The checker requires current compiled modules. It does not check freshness
of those modules itself, prove executability, or grant kernel qualification.
Use the established build and qualification commands for those guarantees.
In particular, an executable-construction role is a reviewed description,
not a certified executable property. No Lean source parser is maintained
by this inventory.

## First reviewed interfaces

- The headline theorem is `exists_subexponential_countSAT`, supported by
  `theMachine_accepts`. The named machine is the reviewed construction; its executable status is established separately.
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
