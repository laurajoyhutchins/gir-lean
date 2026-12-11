# Hosted acceptance qualification

**Completed 11 December 2026.** PR [#258](https://github.com/laurajoyhutchins/gir-lean/pull/258) was fully qualified and merged into main. This receipt concerns the integrated tree, not the original local archive.

| Identity | Value |
| --- | --- |
| Pinned Lean | 4.34.1 |
| PR head | `d7f042c3ad3b026b2d5ee2bd737771783e9af2db` |
| Base at qualification | `45e34cd01f6c69f7e538338e8f59bb05f59e24f6` |
| Tested merge commit | `6e1cfd52fa7c7070cfb91fa8c6b208df9fe8541e` |
| Actual merged commit | `16f57c481d212935cb32f63f94a044aa1887599e` |
| Identical Git tree at both merge commits | `de7b135cefcf98e7e492f62578111e42fdb28904` |
| Full workflow | [48871607288](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48871607288) |
| Full job | [150289470193](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48871607288/job/150289470193) |
| Workflow completion | 2026-12-11 21:02:48 UTC |
| Ledger receipt | `full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288` |

## Results

| Gate | Result |
| --- | --- |
| Pinned dependencies and mathematical boundaries | Passed |
| Standalone Lake package build | Passed (2,830 jobs) |
| Blueprint declarations | Passed (40 active links and their axiom allowlist) |
| Fresh isolated source replay | Passed (449 modules, two workers) |
| Repository declaration axiom audit | Passed (7,963 declarations) |
| Transitive axiom reports | Passed (10,621 reports) |
| Differential fixtures | Passed as part of the full qualification |

The focused complexity workflow [48871607341](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48871607341), blueprint workflow [48871607380](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48871607380), and proof-completion ledger workflow [48871607283](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48871607283) also succeeded.

The build and fresh replay both reported:

~~~text
'GIR.Complexity.PolyTFinalTheorem.theMachine' depends on axioms: [propext, Classical.choice, Quot.sound]
'GIR.Complexity.PolyTFinalTheorem.theMachine_accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

No unauthorized axioms or admissions were accepted by the qualification gate. Git tree identity was checked after merging, not inferred merely from the PR head.

## Scope

The final theorem binds one finite program to exact counting on all finite CNF and uniform subexponential time on width-at-most-three inputs. The frozen contract was not weakened. The historical [local checkpoint](frozen-acceptance-local-checkpoint.md) and [229-source manifest](frozen-acceptance-source-manifest.json) are unchanged; six integrated source blobs differ from that original local inventory. The fresh hosted replay qualifies the later integrated tree.

The canonical [legacy retirement](legacy-machine-retirement.md) and [source pruning](canonical-source-pruning.md) removed 321 obsolete source files without changing any of the 229 integrated acceptance paths. The remaining source tree retains maintained mathematical roots, compiler and contract dependencies and 15 active test modules.

The evidence establishes formal kernel qualification and repository integration. It does not establish independent external validation of the formal specification, manuscript statement equivalence, the machine-model interpretation or an independently verified refutation of ETH. A concrete extracted transition table and empirical performance measurements are also not established. The independent execution-injection certificate is supplementary, not an acceptance premise.
