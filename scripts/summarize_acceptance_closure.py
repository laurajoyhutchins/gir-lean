#!/usr/bin/env python3
"""Validate and summarize the Lean declaration inventory. No deletion decisions."""
import argparse
from collections import Counter, defaultdict
import csv
from pathlib import Path

ACCEPTANCE = "GIR.Complexity.PolyTFinalTheorem."
ROOTS = {
    "machine": ACCEPTANCE + "theMachine",
    "acceptance": ACCEPTANCE + "theMachine_accepts",
    "existence": ACCEPTANCE + "exists_subexponential_countSAT",
    "typed": "GIR.Complexity.PolyTContractCounter.wordCounter",
    "typed_uniform": "GIR.Complexity.PolyTDFS.sparsifiedCounter_exact_subexponential_on_rawCNF",
}
TAGS = set(ROOTS)
REQUIRED = {
    ACCEPTANCE + "theMachine",
    ACCEPTANCE + "theMachine_accepts",
    ACCEPTANCE + "wordCounter_compiles_with_polynomial_overhead",
    "GIR.Complexity.PolyTContractCounter.wordCounter",
    "GIR.Complexity.PolyTContractCounter.wordCounter_exact_subexponential_on_width3",
    "GIR.Complexity.PolyTContractCounter.wordCounter_exact_above_width3",
    "GIR.Complexity.PolyTDFS.sparsifiedCounter_exact_subexponential_on_rawCNF",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def read_inventory(path):
    catalog, roots, totals = {}, {}, {}
    nodes, edges = defaultdict(set), defaultdict(set)
    schema = None
    with path.open(encoding="utf-8", newline="") as f:
        for row in csv.reader(f, delimiter="\t", quoting=csv.QUOTE_NONE):
            if not row:
                continue
            typ, *v = row
            if typ == "schema":
                require(schema is None and v == ["3"], "unexpected schema")
                schema = v[0]
            elif typ == "decl":
                mod, name, kind = v
                require(name not in catalog, "duplicate declaration: " + name)
                catalog[name] = (mod, kind)
            elif typ == "root":
                tag, root = v
                require(tag not in roots, "duplicate root: " + tag)
                roots[tag] = root
            elif typ == "node":
                tag, name = v
                require(name not in nodes[tag], "duplicate reachable node: " + name)
                nodes[tag].add(name)
            elif typ == "edge":
                tag, a, b = v
                edges[tag].add((a, b))
            elif typ == "summary":
                tag, local, total, axioms = v
                require(tag not in totals, "duplicate summary: " + tag)
                totals[tag] = (int(local), int(total), set(filter(None, axioms.split(","))))
            else:
                raise ValueError("unknown record: " + typ)
    require(schema == "3", "missing schema")
    require(set(roots) == set(totals) == set(nodes) == TAGS, "incomplete root inventory")
    require(roots == ROOTS, "unexpected root declaration names")
    require(set(edges) <= TAGS, "unexpected edge tag")
    require(bool(catalog), "empty declaration catalog")
    for tag in TAGS:
        local, total, axs = totals[tag]
        require(roots[tag] in nodes[tag], "root missing: " + tag)
        require(len(nodes[tag]) == local <= total, "inconsistent count: " + tag)
        require(nodes[tag] <= catalog.keys(), "unknown local declaration: " + tag)
        require(axs <= ALLOWED_AXIOMS, "unexpected axiom: " + tag)
        for a, b in edges[tag]:
            require(a in catalog or b in catalog, "external-only edge")
            require(a not in catalog or a in nodes[tag], "missing edge source")
            require(b not in catalog or b in nodes[tag], "missing edge destination")
    require(REQUIRED <= nodes["acceptance"], "expected acceptance dependencies absent: "
            + ", ".join(sorted(REQUIRED - nodes["acceptance"])))
    require(nodes["machine"] <= nodes["acceptance"], "machine not in acceptance closure")
    require(nodes["acceptance"] <= nodes["existence"], "acceptance not in existential closure")
    return catalog, roots, totals, nodes

def summarize(catalog, roots, totals, nodes, out):
    accepted = nodes["acceptance"]
    typed = nodes["typed"] | nodes["typed_uniform"]
    require(typed <= accepted, "expected typed algorithm not in acceptance closure")
    modules = defaultdict(set)
    for name, (mod, _) in catalog.items():
        modules[mod].add(name)
    out.mkdir(parents=True, exist_ok=True)
    with (out / "declarations.tsv").open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["module", "name", "kind", "classification", *sorted(TAGS)])
        for name, (mod, kind) in sorted(catalog.items(), key=lambda p: (p[1][0], p[0])):
            cls = ("machine" if name in nodes["machine"] else "acceptance-only" if name in accepted
                   else "outside-acceptance")
            w.writerow([mod, name, kind, cls, *(int(name in nodes[t]) for t in sorted(TAGS))])
    with (out / "modules.tsv").open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["module", "catalog", "acceptance", "machine", "typed", "typed_uniform", "outside_acceptance"])
        for mod, ns in sorted(modules.items()):
            w.writerow([mod, len(ns), len(ns & accepted), len(ns & nodes["machine"]),
                        len(ns & nodes["typed"]), len(ns & nodes["typed_uniform"]), len(ns - accepted)])
    outside = sorted(m for m, ns in modules.items() if not ns & accepted)
    zero_gir = [m for m in outside if m.startswith("GIR.")]
    zero_oai = [m for m in outside if m.startswith("OAI.")]
    group = Counter(m.split(".")[0] for m in outside)
    report = ["# Acceptance declaration closure", "",
              "Counts include generated and private declarations in the loaded environment.",
              "Outside acceptance means **not reachable from the named acceptance theorem**, not safe to delete.",
              "Elaboration, instances, syntax extensions, build targets, tests and public APIs remain separate obligations.",
              "", "| Root | Repository declarations | All reachable declarations |",
              "|---|---:|---:|"]
    for t in sorted(TAGS):
        local, total, _ = totals[t]
        report.append(f"| {t} | {local} | {total} |")
    report += ["", f"- Catalog: {len(catalog)} declarations across {len(modules)} modules.",
               f"- Acceptance-only (excluding machine closure): {len(accepted - nodes['machine'])}.",
               f"- Outside acceptance closure: {len(catalog) - len(accepted)} declarations; {len(outside)} modules with zero reachable declarations.",
               f"- Zero-acceptance module groups: {dict(sorted(group.items()))}.",
               "", "## GIR modules with no acceptance-reachable declarations", ""]
    report.extend("- `" + m + "`" for m in zero_gir)
    report += ["", "## OAI modules with no acceptance-reachable declarations", ""]
    report.extend("- `" + m + "`" for m in zero_oai)
    report += ["", "## Scope", "", "This is not a proof of semantic equivalence or a new independent kernel replay. "
               "Reachability is measured from the named roots in the exact built environment. "
               "Only edges touching the repository are emitted; traversal itself crosses all package boundaries.", ""]
    result = "\n".join(report)
    (out / "report.md").write_text(result, encoding="utf-8")
    print(result)

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("inventory", type=Path)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    summarize(*read_inventory(a.inventory), a.out)
