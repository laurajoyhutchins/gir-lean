"""Advisory generalized helper source previews using the native scorer."""
import difflib
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from .descent import _run, _rank, compile_variant
from .inspection import NAME
from .structural import SOURCE

CHECKER = SOURCE.with_name("HelperRoundTrip.lean")


def compare_helper(root, env, before, after, module, helper, members):
    """One kernel comparison for preview and qualified replay alike."""
    if (not 2 <= len(members) <= 8 or len(set(members)) != len(members)
            or helper in members or any(not NAME.fullmatch(n)
                                        for n in [module, helper, *members])):
        raise ValueError("unsupported helper or member names")
    proof = json.loads(_run(root, env, "--run", str(CHECKER),
                            str(before), str(after), module, helper, *members))
    expected = {"status": "kernel-checked", "module": module, "helper": helper,
                "members": members, "acceptanceEvidence": False}
    if proof != expected:
        raise ValueError("invalid compiled helper comparison")
    return proof


def compare_bundle(root, env, before, after, host, helper, members, retained):
    """Use the same kernel checker for a collection of edited modules."""
    if (not 2 <= len(members) <= 8 or len(set(members)) != len(members)
            or helper in members or host not in retained or retained != sorted(set(retained))
            or any(not NAME.fullmatch(n) for n in [host, helper, *members, *retained])):
        raise ValueError("unsupported helper bundle names")
    proof = json.loads(_run(root, env, "--run", str(CHECKER), "--bundle",
                            str(before), str(after), host, helper, *retained, "--", *members))
    expected = {"status": "kernel-checked", "host": host, "helper": helper,
                "members": members, "retainedModules": retained, "acceptanceEvidence": False}
    if proof != expected:
        raise ValueError("invalid compiled bundle comparison")
    return proof


def preview_helper(root, module, source, plan, *, search_path):
    """Compile both variants and compare actual kernel expressions; propose one source edit."""
    root = Path(root).resolve()
    helper = plan["helper"]
    members = [m["name"] for m in plan["members"]]
    result = {"module": module.name, "path": module.path.relative_to(root).as_posix(),
              "kind": "helper", "helper": helper, "members": members, "acceptanceEvidence": False,
              "sourceSha256": hashlib.sha256(source).hexdigest(), "heartbeats": "unmeasured"}
    if (not 2 <= len(members) <= 8 or len(set(members)) != len(members)
            or helper in members or any(not NAME.fullmatch(n)
                                        for n in [module.name, helper, *members])):
        return {**result, "status": "unsupported", "reason": "unsupported helper or member names"}
    env = dict(os.environ, LEAN_PATH=search_path)
    with tempfile.TemporaryDirectory(prefix="lean-helper-descent-") as directory:
        scratch = Path(directory)
        baseline = scratch / "Input.lean"
        baseline.write_bytes(source)
        plan_file = scratch / "plan.json"
        plan_file.write_text(json.dumps(plan), encoding="utf-8")
        try:
            row = json.loads(_run(root, env, "--run", str(SOURCE), "--helper-preview",
                                  str(baseline), str(plan_file)))
            if (row.get("helper") != helper or row.get("members") != members
                    or row.get("parseOnly") is not True or row.get("acceptanceEvidence") is not False
                    or row.get("heartbeats") != "unmeasured"):
                raise ValueError("invalid helper preview identity")
            if row.get("status") == "unsupported":
                return {**result, "status": "unsupported", "reason": row["reason"]}
            old, new = _rank(row["before"]), _rank(row["after"])
            if row.get("status") != ("improving" if new < old else "not-improving"):
                raise ValueError("inconsistent structural rank")
            edited = row["source"].encode("utf-8")
            result.update(before=row["before"], after=row["after"],
                          candidateSha256=hashlib.sha256(edited).hexdigest())
            if not new < old:
                return {**result, "status": "not-improving"}
            before, after = scratch / "before", scratch / "after"
            compile_variant(root, env, before, module, source)
            compile_variant(root, env, after, module, edited)
            proof = compare_helper(root, env, before, after, module.name, helper, members)
            patch = "".join(difflib.unified_diff(
                source.decode("utf-8").splitlines(keepends=True),
                edited.decode("utf-8").splitlines(keepends=True),
                fromfile="a/" + result["path"], tofile="b/" + result["path"]))
            return {**result, "status": "module-checked", "comparison": proof,
                    "patch": patch, "affectedQualification": "required",
                    "startByte": 0, "endByte": len(source), "replacement": edited.decode("utf-8")}
        except (ValueError, KeyError, TypeError, AttributeError, subprocess.TimeoutExpired) as exc:
            return {**result, "status": "not-verified", "reason": str(exc)[-8000:]}


def helper_previews(root, project, report, limit, *, search_path=None):
    """Select bounded same-module plans from the existing discovery report."""
    if type(limit) is not int or limit <= 0 or not report.get("propose"):
        raise ValueError("helper previews require --propose and a positive limit")
    modules = project.qualification_modules()
    if search_path is None:
        search_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                              cwd=root, text=True).strip()
    entries = {}
    for group in report["groups"]:
        proposal = group.get("proposal") or {}
        plan = proposal.get("sourcePlan")
        if proposal.get("status") != "kernel-checked" or not isinstance(plan, dict):
            continue
        members = [m["name"] for m in plan["members"]]
        owners = {m["name"]: m["module"] for m in group["members"]}
        if (not 2 <= len(members) <= 8 or len(set(members)) != len(members)
                or set(members) != set(owners) or len(set(owners.values())) != 1
                or proposal.get("helper") != plan["helper"]
                or any(n.rpartition(".")[0] != plan["helper"].rpartition(".")[0] for n in members)):
            continue
        module = next(iter(owners.values()))
        entries[(module, tuple(members), plan["helper"])] = plan
    rows = []
    for key in sorted(entries)[:limit]:
        module = modules[key[0]]
        source = project.read_source(module.path).encode("utf-8")
        rows.append(preview_helper(root, module, source, entries[key], search_path=search_path))
    from .helper_placement import cross_module_placements
    return {"kind": "advisory-helper-descent", "eligible": len(entries), "limit": limit,
            "rows": rows, "crossModulePlacements": cross_module_placements(project, report, limit),
            "acceptanceEvidence": False}
