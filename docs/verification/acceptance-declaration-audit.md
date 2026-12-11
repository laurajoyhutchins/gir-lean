# Acceptance declaration audit

The baseline is #271 at `765283f275df1e1bb261441ec62a6009a4067c97`, which passed focused kernel qualification.
The named machine and acceptance theorem are unchanged. This audit traverses
kernel ConstantInfo types and values, including opaque theorem bodies, inductive
families and recursor rules, across repository and external packages. The loaded
environment includes GIR, GIRTests and AnthropicProbe; it is not a source-level
inventory of modules outside those imports. The catalog includes private and
generated declarations. Six roots separate the selected machine, final
acceptance, typed execution and two earlier reference certificates.

Run after building GIR, GIRTests and AnthropicProbe:

    lake env lean scripts/AcceptanceVendorClosure.lean
    python3 scripts/summarize_acceptance_closure.py acceptance-closure.tsv --out audit

The report and raw TSV are qualified by schema checks, root membership,
allowlisted axioms, edge closure and count consistency. CI attaches the exact
checkout commit and uploads the files after the normal focused check, only on
audit tooling changes or explicit workflow dispatch. No new source proof,
compiler change or deletion is made.

Do not interpret unreachable declarations as dead source: elaborator-only
instances, tactics, syntax, imported modules, tests, independent checks and
public results can still require them. The next step is to select an isolated
candidate, prove or preserve relevant public interfaces and rebuild from source.

The first run passed normal focused checks and 9,693 transitive axiom reports, but timed out during Lean traversal before generating the actual inventory. The audit now memoizes declaration adjacency across roots, deduplicates work when enqueuing, and uses a 30-minute total job budget only when the audit is selected. Qualified build cache is saved before the audit. Synthetic Python test reports are suppressed so their fixture counts cannot be confused with measured results.
