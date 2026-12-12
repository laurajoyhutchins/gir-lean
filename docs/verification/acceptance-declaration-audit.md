# Acceptance declaration audit

The original four-root audit baseline was main after the admitted producer retirement
(#282, `77f584a63b46eee354671d6f70d5a7d3d0dcb427`). The named machine and acceptance theorem remain
unchanged. The inventory traverses kernel ConstantInfo types and values,
including opaque theorem bodies, mutual inductive families, constructors
and recursor rules, across repository and external packages. It loads GIR,
GIRTests and AnthropicProbe; this is not an inventory of every source file
outside those imports. Private and generated declarations are included.

Schema 3 now traces five roots: the named machine, final acceptance,
public existential theorem, typed word counter and its uniform DFS certificate.
The public existential root is retained from current main. Exact root identities,
root inclusion, counts, edge endpoints and the axiom allowlist are checked.
The earlier reference exactness and charge roots were retired; their
historical results are preserved below rather than fabricated for main.

## Qualified historical baseline

The original six-root inventory at audit head
`6af44f1307bd762e4e0300b7d3551605cea0a095`, stacked on #271, passed
[focused qualification](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48896734207).
[Full historical artifact](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48896734207/artifacts/16580493088).

| Root | Repository declarations | Total reachable declarations |
| --- | ---: | ---: |
| machine | 1833 | 8027 |
| acceptance | 4690 | 24292 |
| typed | 424 | 1803 |
| typed_uniform | 4151 | 23677 |
| reference_exact (retired) | 1933 | 20733 |
| reference_charge (retired) | 2717 | 21668 |

Catalog: 10,125 declarations in 347 loaded modules. Of these, 5,435
declarations and 129 modules were outside acceptance reachability; 889
declarations were reference-only. These numbers describe the historical
environment, not current main. They informed #273, #279 and #282.
The post-retirement measurements must be generated from the new checkout.
The earlier four-root focused audit passed in [run 48917569139](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48917569139); this five-root reconciliation requires a new receipt.

## Reproduction

After building GIR, GIRTests and AnthropicProbe:

    lake env lean scripts/AcceptanceVendorClosure.lean
    python3 scripts/summarize_acceptance_closure.py acceptance-closure.tsv --out audit

The focused CI audit records the exact checkout SHA and uploads the raw
inventory, declaration/module classifications and Markdown report. It runs
on audit tooling changes or explicit workflow dispatch, using the existing
30-minute conditional job budget and saving qualified build cache first.

Unreachable declarations are not necessarily removable: elaboration-only
instances, tactics, syntax, tests, imported modules and maintained APIs
remain separate obligations. In particular, constructive compiler witnesses
are retained for extraction even if outside the existing acceptance
theorem. No changes to the canonical executable or mathematical proofs
are made by this audit.
