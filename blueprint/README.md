# Mathematical blueprint

**Constructive Geographic Information Retrieval and Exact Counting**

A completed Lean 4 formalization of the exact counting argument of [Noam Mazor and Rafael Pass, ECCC TR26-347 (2026)](https://eccc.weizmann.ac.il/report/2026/347/). The manuscript presents the retrieval and contraction theory, count-preserving reductions, the explicit coupled schedule, and the finite-machine acceptance theorem of the locally replayed and hosted-qualified frozen proof. The underlying counting algorithm is attributed to the source paper. Start with the [principal Lean theorem](../GIR/Complexity/Composition/PolyTFinalTheorem.lean), its [acceptance contract](../research/contract/FrozenContract.lean) and the [hosted qualification receipt](../docs/verification/hosted-acceptance-qualification.md). The manuscript also credits Dell, Husfeldt, Marx, Taslaman and Wahlén for counting sparsification, Impagliazzo, Paturi and Zane for sparsification, Impagliazzo and Paturi for ETH, the index coding literature, and the OpenAI, Anthropic, Lean and mathlib developments. See the [introduction](src/chapters/introduction.tex) and [bibliography](src/references.bib) for the scope of each contribution.

The frozen final theorem was locally kernel-replayed and the integrated tree fully qualified in hosted CI on 11 December 2026, then merged into main. The 40 active declaration links passed the axiom audit. Independent reproduction by external reviewers and mathematical statement review remain outstanding. See the [hosted receipt](../docs/verification/hosted-acceptance-qualification.md). See the [reviewer guide](../docs/REVIEW.md) for the exact contract and evidence boundary.

The author, Laura Hutchins, is an electrical engineer and mathematics hobbyist. The project was inspired by recent AI-assisted mathematics in Lean, particularly [Levent Alpöge and Claude's Riemann hypothesis formalization](https://alpo.ge/remark.pdf).

The research was conducted with substantial assistance from OpenAI's GPT models and supplementary mathematical feedback from Anthropic's Claude Opus 5.5. The manuscript's introduction includes a dedicated AI-assistance disclosure, separate from citations to the labs' formal proof infrastructure and from kernel qualification.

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

## Public research site

The landing page presents four resources: the mathematical PDF, the interactive dependency graph, the formal verification guide and the source tree at the exact published revision. After rendering PDF and HTML, assemble a local preview from the repository root:

~~~sh
python3 blueprint/site/assemble.py --revision "$(git rev-parse HEAD)" \
  --repository laurajoyhutchins/gir-lean --output /tmp/gir-site
python3 -m http.server 8000 --directory /tmp/gir-site
~~~

The landing page uses a compact single-column phone layout, a two-column tablet/desktop layout and an HTML reading option alongside the PDF. The published blueprint adds responsive styles, preserves the full interactive graph, and links back to the theorem text as a small-screen alternative. The output directory must not already exist. The blueprint workflow builds the same site for review and deploys it to GitHub Pages only from main, after a successful manuscript build. Publication is distinct from kernel qualification.

## Mathematical source

Start at [content.tex](src/content.tex). The PDF and HTML share the same mathematical content; the HTML includes the dependency graph. The layout follows [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint).

Use stable semantic labels and standard dependency annotations. Mark open obligations with the notready annotation. Add Lean declaration links after matching their statements and hypotheses; use leanok only after independent verification of the relevant statement or proof. Declaration existence is not a proof audit.

The blueprint links selected declarations in the public Lean import closure. A link identifies a formal counterpart or component, not necessarily an identical statement. No theorem is marked fully formalized merely because a related declaration exists. See [formal correspondence](correspondence.md) for the scope of each link. After `lake build`, run `python3 blueprint/checks/check_declarations.py` to check declaration resolution and inspect axiom dependencies.

The robust retrieval and geographic chapters develop the concrete construction. The counting chapter states the now-qualified generic and scheduled exactness results. The reductions and uniform-algorithm chapters distinguish exact counting and the fixed executable traversal from machine-time analysis.

The complexity chapter distinguishes the fixed-rate sparse reference analysis from the actual dense ownership quotient, explicit growing-parameter dimensions, reachable-state bounds and the final finite Boolean-stack lowering. The final proof sources are integrated. The manuscript cites frozen-closure declarations by name; additional active Lean links may be added after checking statement correspondence. The existing 40 active links passed hosted qualification.

See [mathematical verification boundaries](verification.md) for the review checklist and independent finite algebraic checks.

The kernel CI reuses its existing Lake build for declaration-link qualification. The check requires each linked declaration's axiom report and permits only `propext`, `Classical.choice`, and `Quot.sound`.
