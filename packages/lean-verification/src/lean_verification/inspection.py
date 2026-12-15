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


def render(mode, imports, modules, roots=(), template=TEMPLATE, *, propose=False, targets=()):
    imports = list(dict.fromkeys(imports))
    names(imports)
    selected = names(sorted(modules))
    if not modules:
        raise ValueError("Empty inspection scope")
    if mode == "axioms":
        call = f"GIRInspect.auditAxioms {selected}"
    elif mode == "statements":
        call = f"GIRInspect.auditStatements {selected}"
    elif mode == "consolidation":
        call = f"GIRInspect.discoverConsolidation {selected} {str(propose).lower()}"
    elif mode == "demand":
        target_names = names(sorted(set(targets or modules)))
        if not set(targets).issubset(modules):
            raise ValueError("Demand targets outside inspection scope")
        call = f"GIRInspect.discoverDemand {selected} {target_names}"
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
    if mode == "demand":
        source += "\n" + template.with_name("Demand.lean").read_text(encoding="utf-8")
    return ("".join(f"import {m}\n" for m in imports) +
            source +
            "\nset_option maxHeartbeats 0 in\n" +
            "set_option pp.fullNames true in\n" +
            f"run_cmd {call}\n")


def _validate_field_demand(value):
    """Validate an advisory field report without interpreting its absences."""
    if not isinstance(value, dict):
        raise ValueError("Missing field demand")
    args = value.get("arguments")
    if not isinstance(args, list) or not all(isinstance(a, str) for a in args):
        raise ValueError("Malformed field demand arguments")

    def validate_summary(s):
        if not isinstance(s, dict) or type(s.get("truncated")) is not bool:
            raise ValueError("Malformed field demand summary")
        for key in ("calls", "materializers", "unexpanded"):
            names = s.get(key)
            if not isinstance(names, list) or not all(isinstance(n, str) for n in names):
                raise ValueError("Malformed field demand references")
        uses = s.get("uses")
        if not isinstance(uses, list):
            raise ValueError("Malformed field demand uses")
        for u in uses:
            if (not isinstance(u, dict) or type(u.get("argument")) is not int
                    or not 0 <= u["argument"] < len(args)
                    or not isinstance(u.get("path"), list)
                    or not all(isinstance(p, str) and p.rpartition(".")[2].isdigit()
                               for p in u["path"])):
                raise ValueError("Malformed field demand path")

        observers = s.get("observers")
        observations = s.get("observations")
        if not isinstance(observers, list) or not all(isinstance(n, str) for n in observers):
            raise ValueError("Malformed observer references")
        if not isinstance(observations, list):
            raise ValueError("Malformed observations")
        for o in observations:
            if (not isinstance(o, dict) or o.get("mode") not in {"full", "cardinality", "emptiness"}
                    or {"argument": o.get("argument"), "path": o.get("path")} not in uses):
                raise ValueError("Malformed observation path or mode")

    validate_summary(value.get("all"))
    if "branch" not in value:
        raise ValueError("Missing branch demand")
    branch = value["branch"]
    if branch is not None:
        if not isinstance(branch, dict) or set(branch) != {"guard", "then", "else"}:
            raise ValueError("Malformed branch demand")
        for summary in branch.values():
            validate_summary(summary)


def discover(root, modules, *, propose=False, targets=(), mode="consolidation", env=None):
    """Run an advisory pass on already compiled project modules."""
    import json
    import subprocess
    import tempfile
    from .resources import lean_command

    selected = sorted(set(modules))
    if mode not in {"consolidation", "demand"}:
        raise ValueError("Unknown discovery mode")
    target_modules = sorted(set(targets or selected))
    with tempfile.TemporaryDirectory(prefix="lean-discovery-") as tmp:
        entry = Path(tmp) / "Discover.lean"
        entry.write_text(render(mode, selected, selected, propose=propose, targets=target_modules), encoding="utf-8")
        result = subprocess.run([*lean_command(lake_env=env is None), str(entry)],
                                cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
    rows = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    if not rows:
        raise ValueError("Missing discovery report")
    header, *groups = rows
    if mode == "demand":
        if (header.get("kind") != "demand-report" or header.get("advisory") is not True
                or header.get("modules") != selected or header.get("targets") != target_modules
                or header.get("candidateDeclarations") != len(groups)):
            raise ValueError("Invalid or incomplete demand report")
        if len({g.get("name") for g in groups}) != len(groups):
            raise ValueError("Duplicate demand candidates")
        for g in groups:
            if (not g.get("name") or g.get("module") not in target_modules
                    or not isinstance(g.get("findings"), list)
                    or not isinstance(g.get("sunkLets"), int) or g["sunkLets"] < 0
                    or (g["sunkLets"] == 0 and g.get("proposal") is not None)
                    or (g["sunkLets"] > 0 and (not isinstance(g.get("proposal"), dict)
                        or g["proposal"].get("status") not in {"kernel-checked", "not-verified"}))):
                raise ValueError("Malformed demand candidate")
            _validate_field_demand(g.get("fieldDemand"))
            if "observationProposal" not in g:
                raise ValueError("Missing observation proposal")
            op = g["observationProposal"]
            if op is not None and (not isinstance(op, dict) or op.get("status") not in {"kernel-checked", "not-verified"}):
                raise ValueError("Malformed observation proposal")
        return {**header, "candidates": groups}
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
