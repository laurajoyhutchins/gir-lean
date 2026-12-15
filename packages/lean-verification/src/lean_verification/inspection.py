"""Project-independent rendering of Lean environment inspectors."""
from pathlib import Path
import re

TEMPLATE = Path(__file__).resolve().parent / "lean/Inspect.lean"
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")


def names(values):
    values = list(dict.fromkeys(values))
    if any(not NAME.fullmatch(n) for n in values):
        raise ValueError("Invalid inspection module or declaration name")
    return "#[" + ", ".join("`" + n for n in values) + "]"


def render(mode, imports, modules, roots=(), template=TEMPLATE, *, propose=False):
    imports = list(dict.fromkeys(imports))
    names(imports)
    selected = names(sorted(modules))
    if not modules:
        raise ValueError("Empty inspection scope")
    if mode == "axioms":
        call = f"GIRInspect.auditAxioms {selected}"
    elif mode == "catalog":
        call = f"GIRInspect.auditCatalog {selected}"
    elif mode == "consolidation":
        call = f"GIRInspect.discoverConsolidation {selected} {str(propose).lower()}"
    elif mode == "acceptance":
        if not roots:
            raise ValueError("Empty acceptance roots")
        names(roots.values())
        if any(not re.fullmatch(r"[a-z_]+", tag) for tag in roots):
            raise ValueError("Invalid acceptance tag")
        tagged = "#[" + ", ".join(f'("{tag}", `{root})' for tag, root in roots.items()) + "]"
        call = f"GIRInspect.auditAcceptance {tagged} {selected}"
    elif mode == "closure":
        if not roots:
            raise ValueError("Empty declaration roots")
        call = f"GIRInspect.auditClosure {names(roots)} {selected}"
    else:
        raise ValueError(f"Unknown inspection mode: {mode}")
    source = template.read_text()
    if mode == "consolidation":
        # Reuse the typed core and declaration adapter in the scratch inspector.
        for name, dependency in (("AntiUnify.lean", "Lean"),
                                 ("DeclarationProposal.lean", "AntiUnify"),
                                 ("ApplicationClusters.lean", "Lean")):
            first, sep, rest = template.with_name(name).read_text(encoding="utf-8").partition("\n")
            if not sep or first != f"import {dependency}":
                raise ValueError("Unexpected optimizer module header: " + name)
            source += "\n" + rest
        source += "\n" + template.with_name("Consolidation.lean").read_text(encoding="utf-8")
    return ("".join(f"import {m}\n" for m in imports) +
            source +
            "\nset_option maxHeartbeats 0 in\n" +
            "set_option pp.fullNames true in\n" +
            f"run_cmd {call}\n")


def collect(root, modules, mode, *, propose=False, env=None):
    """Run the shared inspector against already compiled modules."""
    import json
    import subprocess
    import tempfile
    from .resources import lean_command

    selected = sorted(set(modules))
    with tempfile.TemporaryDirectory(prefix="lean-inspection-") as tmp:
        entry = Path(tmp) / "Discover.lean"
        entry.write_text(render(mode, selected, selected, propose=propose), encoding="utf-8")
        result = subprocess.run([*lean_command(lake_env=env is None), str(entry)],
                                cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
    rows = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    if mode == "catalog":
        from .declaration_store import validate_catalog
        return validate_catalog(selected, rows)
    return rows


def discover(root, modules, *, propose=False):
    """Run advisory discovery on all supplied, already compiled project modules."""
    selected = sorted(set(modules))
    rows = collect(root, selected, "consolidation", propose=propose)
    if not rows:
        raise ValueError("Missing consolidation report")
    header, *groups = rows
    if (header.get("kind") != "consolidation-report" or not header.get("advisory")
            or header.get("modules") != selected or header.get("propose") != propose):
        raise ValueError("Invalid consolidation scope")
    for category, count in (("structural-match", "exactGroups"),
                            ("local-constant-shape", "shapeGroups"),
                            ("typed-application", "applicationGroups")):
        if sum(g.get("kind") == category for g in groups) != header[count]:
            raise ValueError("Incomplete consolidation report")
    for group in groups:
        members = group.get("members", [])
        if (group.get("kind") not in {"structural-match", "local-constant-shape", "typed-application"}
                or len(members) < 2
                or (group.get("kind") == "typed-application" and len(members) > 8)
                or len({m["name"] for m in members}) != len(members)
                or any(m["module"] not in selected for m in members)):
            raise ValueError("Malformed consolidation group")
    return {**header, "groups": groups}
