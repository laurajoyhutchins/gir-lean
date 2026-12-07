# Mathematical blueprint

**Constructive Geographic Information Retrieval and Exact Counting**

An independent computational treatment and formalization of the argument of [Noam Mazor and Rafael Pass, ECCC TR26-347 (2026)](https://eccc.weizmann.ac.il/report/2026/347/). The aim is reusable retrieval and contraction theory, an executable counter, and a verified uniform bit-cost theorem. The underlying counting algorithm is attributed to the source paper.

This project is in progress and does not establish a refutation of the Exponential Time Hypothesis.

## Build

On Debian or Ubuntu, install TeX Live, latexmk, Graphviz and its development headers:

~~~sh
sudo apt-get install latexmk texlive-latex-recommended texlive-latex-extra texlive-fonts-recommended graphviz libgraphviz-dev pkg-config build-essential python3-dev python3-venv
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r blueprint/requirements.txt
leanblueprint pdf
leanblueprint web
leanblueprint serve
~~~

Run from the repository root. Outputs are blueprint/print/print.pdf and blueprint/web/index.html. To build just the PDF without Python, run latexmk from blueprint/src.

The direct Python dependency is pinned; system and transitive versions are not yet locked.

## Mathematical source

Start at [content.tex](src/content.tex). The PDF and HTML share the same mathematical content; the HTML includes the dependency graph. The layout follows [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint).

Use stable semantic labels and standard dependency annotations. Mark open obligations with the notready annotation. Add Lean declaration links after matching their statements and hypotheses; use leanok only after independent verification of the relevant statement or proof. Declaration existence is not a proof audit.

The blueprint links selected declarations in the public Lean import closure. A link identifies a formal counterpart or component, not necessarily an identical statement. No theorem is marked fully formalized merely because a related declaration exists. See [formal correspondence](correspondence.md) for the scope of each link. After `lake build`, run `python3 blueprint/checks/check_declarations.py` to check declaration resolution and inspect axiom dependencies.

The robust retrieval chapter develops integer-linear identities, occupied-block restriction and an explicit rational parameter choice. The geographic chapter explains their composition via coordinate swaps; the all-input placement and global advice budget are established as written mathematical arguments. Executable correspondence and uniform bit complexity remain open integration obligations.

The complexity chapter bounds signed coefficient widths, sparse-list work, fixed-parameter enumeration and gives a conditional effective uniform scheduler. A common-machine cost refinement and executable counting sparsification remain open.

See [mathematical verification boundaries](verification.md) for the review checklist and independent finite algebraic checks.

The kernel CI reuses its existing Lake build for declaration-link qualification. The check requires each linked declaration's axiom report and permits only `propext`, `Classical.choice`, and `Quot.sound`.
