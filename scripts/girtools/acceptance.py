#!/usr/bin/env python3
"""Validate and summarize the Lean declaration inventory. No deletion decisions."""
import argparse
from collections import Counter, defaultdict
import csv
import json
from lean_verification.graph import reachable, reverse_graph
from pathlib import Path

from .inspection import ACCEPTANCE_ROOTS as ROOTS, REQUIRED_ACCEPTANCE as REQUIRED

ACCEPTANCE = "GIR.Complexity.PolyTFinalTheorem."
TAGS = set(ROOTS)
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

def pruning_candidates(project, catalog=None, nodes=None):
    """Classify source and declaration reachability independently.

    No classification authorizes deletion. The import graph may be needed
    for elaboration, generated declarations, instances, tests or public APIs.
    """
    graph = project.graph()
    registered = set(project.qualification_modules())
    public = reachable(graph, ["GIR"])
    tests = reachable(graph, ["GIRTests"])
    reverse = reverse_graph(graph)
    historical_path = project.root / "docs/verification/frozen-acceptance-source-manifest.json"
    historical = set()
    if historical_path.is_file():
        historical = {item["path"] for item in json.loads(historical_path.read_text())["sources"]}
    by_module = defaultdict(set)
    if catalog is not None:
        for name, (module, _) in catalog.items():
            by_module[module].add(name)
    accepted = nodes["acceptance"] if nodes is not None else None
    rows = []
    for name, mod in project.modules.items():
        path = mod.path.relative_to(project.root).as_posix()
        declarations = by_module[name]
        used = len(declarations & accepted) if accepted is not None else None
        consumers = sorted(reverse[name])
        if name not in registered:
            category = "unregistered-research"
        elif mod.owner == "GIRTests" or name in {"CounterTests", "AnthropicProbe"}:
            category = "maintained-test-or-probe"
        elif accepted is not None and declarations and used == 0 and name in public:
            category = "import-only-or-elaboration-support"
        elif accepted is not None and used and used < len(declarations):
            category = "declaration-review"
        elif name in tests and name not in public:
            category = "supplemental-or-test-dependency"
        elif name not in public:
            category = "outside-public-import-closure"
        else:
            category = "public-proof-support"
        rows.append({
            "module": name, "path": path, "owner": mod.owner, "category": category,
            "registered": name in registered, "public_import": name in public,
            "test_import": name in tests, "historical_manifest": path in historical,
            "direct_consumers": len(consumers), "consumers": ",".join(consumers),
            "catalog": len(declarations) if catalog is not None and name in registered else None,
            "acceptance": used if catalog is not None and name in registered else None,
            "outside_acceptance": len(declarations) - used
                 if used is not None and name in registered else None,
        })
    return sorted(rows, key=lambda r: (
        r["category"] != "unregistered-research", r["public_import"],
        -(r["outside_acceptance"] or 0), r["direct_consumers"], r["module"]))


def write_pruning_candidates(project, out, catalog=None, nodes=None):
    rows = pruning_candidates(project, catalog, nodes)
    out.mkdir(parents=True, exist_ok=True)
    with (out / "pruning-candidates.tsv").open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print("Source inventory: " + str(dict(sorted(Counter(r["category"] for r in rows).items()))))
    for row in rows:
        if row["category"] in {"unregistered-research", "outside-public-import-closure",
                               "supplemental-or-test-dependency"}:
            print(f"Source review: {row['category']} {row['path']} "
                  f"({row['direct_consumers']} direct consumers; historical={row['historical_manifest']})")
    candidates = [r for r in rows if r["category"] in {"declaration-review",
                  "import-only-or-elaboration-support"} and r["outside_acceptance"]]
    for row in sorted(candidates, key=lambda r: (-r["outside_acceptance"], r["module"]))[:15]:
        print(f"Declaration review: {row['module']}: {row['outside_acceptance']} of {row['catalog']} "
              f"outside acceptance; {row['direct_consumers']} direct consumers")
    return rows


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("inventory", type=Path)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args(argv)
    summarize(*read_inventory(a.inventory), a.out)
