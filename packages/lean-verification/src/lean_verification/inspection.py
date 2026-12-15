"""Project-independent rendering of Lean environment inspectors."""
from pathlib import Path
import re

TEMPLATE = Path(__file__).resolve().parent / "lean/Inspect.lean"
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
OPTIMIZER_MODULES = (("AntiUnify", "Lean"), ("DeclarationProposal", "AntiUnify"),
                     ("ApplicationClusters", "Lean"))
OPTIMIZER_EXTRA_SCOPES = ("StructuralScore", "HelperRoundTrip")


def names(values):
    values = list(dict.fromkeys(values))
    if any(not NAME.fullmatch(n) for n in values):
        raise ValueError("Invalid inspection module or declaration name")
    return "#[" + ", ".join("`" + n for n in values) + "]"


def render(mode, imports, modules, roots=(), template=TEMPLATE, *, propose=False, identities=False, indexed=False, lowered_ir=False, compiled_optimizer=False, source_backed=False):
    if source_backed and (mode != "consolidation" or indexed):
        raise ValueError("Source-backed discovery requires full live consolidation")
    if compiled_optimizer and mode != "consolidation":
        raise ValueError("Compiled optimizer requires consolidation mode")
    imports = list(dict.fromkeys([*imports, *(m for m, _ in OPTIMIZER_MODULES if compiled_optimizer)]))
    names(imports)
    selected = names(sorted(modules))
    if not modules:
        raise ValueError("Empty inspection scope")
    if mode == "axioms":
        call = f"GIRInspect.auditAxioms {selected}"
    elif mode == "catalog":
        call = f"GIRInspect.auditCatalog {selected} {str(identities).lower()} {str(lowered_ir).lower()}"
    elif mode == "consolidation":
        call = f"GIRInspect.discoverConsolidation {selected} {str(propose).lower()} {str(indexed).lower()} {str(source_backed).lower()}"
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
        if not compiled_optimizer:
            for module, dependency in OPTIMIZER_MODULES:
                name = module + ".lean"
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


def collect(root, modules, mode, *, propose=False, env=None, identities=False, selection=None, lowered_ir=False, compiled_optimizer=False, source_backed=False):
    """Run the shared inspector against already compiled modules."""
    import json
    import os
    import subprocess
    import tempfile
    from .resources import lean_command

    if lowered_ir and (mode != "catalog" or not identities):
        raise ValueError("Lowered IR requires expression-bearing catalog mode")
    selected = sorted(set(modules))
    with tempfile.TemporaryDirectory(prefix="lean-inspection-") as tmp:
        entry = Path(tmp) / "Discover.lean"
        entry.write_text(render(mode, selected, selected, propose=propose, identities=identities,
                                indexed=selection is not None, lowered_ir=lowered_ir,
                                compiled_optimizer=compiled_optimizer, source_backed=source_backed), encoding="utf-8")
        child_env = env
        if selection is not None:
            if mode != "consolidation":
                raise ValueError("Indexed selection requires consolidation mode")
            candidate_file = Path(tmp) / "candidates.json"
            candidate_file.write_text(json.dumps(sorted(selection["members"].items())), encoding="utf-8")
            child_env = dict(os.environ if env is None else env,
                             LEAN_VERIFICATION_CANDIDATES=str(candidate_file))
        result = subprocess.run([*lean_command(lake_env=env is None), str(entry)],
                                cwd=root, env=child_env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
    return [json.loads(line) for line in result.stdout.splitlines() if line.strip()]


def discover(root, modules, *, propose=False, selection=None, env=None, compiled_optimizer=False, source_backed=False):
    """Run advisory discovery on all supplied, already compiled project modules."""
    selected = sorted(set(modules))
    rows = collect(root, selected, "consolidation", propose=propose, env=env, selection=selection,
                   compiled_optimizer=compiled_optimizer, source_backed=source_backed)
    if not rows:
        raise ValueError("Missing consolidation report")
    header, *groups = rows
    if (header.get("kind") != "consolidation-report" or not header.get("advisory")
            or header.get("modules") != selected or header.get("propose") != propose):
        raise ValueError("Invalid consolidation scope")
    if source_backed and (header.get("sourceBackedOnly") is not True
            or type(header.get("privateEligibleDeclarations")) is not int
            or not 0 <= header["privateEligibleDeclarations"] <= header["eligibleDeclarations"]):
        raise ValueError("Invalid source-backed consolidation scope")
    if selection is not None and (header.get("candidateSource") != "indexed-strict-type"
            or header.get("directUsersSource") != "snapshot"
            or header.get("indexedCandidates") != len(selection["members"])
            or type(header.get("eligibleDeclarations")) is not int
            or not 0 <= header["eligibleDeclarations"] <= len(selection["members"])):
        raise ValueError("Invalid indexed consolidation scope")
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
                or any(m["module"] not in selected for m in members)
                or (selection is not None and any(m["name"] not in selection["members"] for m in members))):
            raise ValueError("Malformed consolidation group")
    report = {**header, "groups": groups}
    if selection is not None:
        report.update(snapshot=selection["snapshot"], snapshotEligibleDeclarations=selection["eligible"],
                      discoveryComplete=False)
    return report


def self_scan(root):
    """Compile the optimizer's real sources and inspect those same declarations.

    Advisory only: no source edit or descent adoption, and no GIR build needed.
    """
    import hashlib
    import os
    import subprocess
    import tempfile
    from .resources import lean_command

    root = Path(root).resolve()
    with tempfile.TemporaryDirectory(prefix="lean-optimizer-self-") as tmp:
        scratch = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(scratch))
        sources = {}
        core = [module for module, _ in OPTIMIZER_MODULES]
        for module in [*core, *OPTIMIZER_EXTRA_SCOPES]:
            data = TEMPLATE.with_name(module + ".lean").read_bytes()
            source = scratch / (module + ".lean")
            source.write_bytes(data)
            sources[module] = hashlib.sha256(data).hexdigest()
            result = subprocess.run(
                lean_command("--root=" + str(scratch), "-DwarningAsError=true",
                             "-o", str(source.with_suffix(".olean")), str(source), threads=1),
                cwd=root, env=env, text=True, capture_output=True)
            if result.returncode:
                raise RuntimeError(result.stdout + result.stderr)
        def scan(modules):
            report = discover(root, modules, propose=True, env=env, compiled_optimizer=True,
                              source_backed=True)
            report["optimizerSources"] = {module: sources[module] for module in modules}
            return report

        report = scan(core)
        # Each standalone executable has a root-level main; do not combine them
        # in one imported environment.
        report["additionalScopes"] = [scan([module]) for module in OPTIMIZER_EXTRA_SCOPES]
        return report
