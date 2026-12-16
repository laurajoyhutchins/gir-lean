"""Advisory generalized helper source previews using the native scorer."""
import difflib
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from .baseline_pool import compile_baseline
from .descent import _run, _rank, compile_variant
from .scoring_session import evaluate_jobs, score_reply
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


def compare_rewrite(root, env, before, after, module, target):
    """Check the re-elaborated body against the original compiled definition."""
    if any(not NAME.fullmatch(n) for n in (module, target)):
        raise ValueError("unsupported rewrite name")
    proof = json.loads(_run(root, env, "--run", str(CHECKER), "--rewrite",
                            str(before), str(after), module, target))
    expected = {"status": "kernel-checked", "module": module, "target": target,
                "acceptanceEvidence": False}
    if proof != expected:
        raise ValueError("invalid compiled rewrite comparison")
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


def _helper_job(root, module, source, plan, *, search_path, score_only=False):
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
            replies = yield [(module.name, ("--helper-preview", str(baseline), str(plan_file)))]
            row = score_reply(replies[0])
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
            if score_only:
                return {**result, "status": "scored-improving", "affectedQualification": "required",
                        "startByte": 0, "endByte": len(source), "replacement": edited.decode("utf-8")}
            before, after = scratch / "before", scratch / "after"
            compile_baseline(replies, compile_variant, root, env, before, module, source)
            compile_variant(root, env, after, module, edited)
            proof = compare_helper(root, env, before, after, module.name, helper, members)
            patch = "".join(difflib.unified_diff(
                source.decode("utf-8").splitlines(keepends=True),
                edited.decode("utf-8").splitlines(keepends=True),
                fromfile="a/" + result["path"], tofile="b/" + result["path"]))
            return {**result, "status": "module-checked", "comparison": proof,
                    "patch": patch, "affectedQualification": "required",
                    "startByte": 0, "endByte": len(source), "replacement": edited.decode("utf-8")}
        except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.TimeoutExpired) as exc:
            return {**result, "status": "not-verified", "reason": str(exc)[-8000:]}


def preview_helper(root, module, source, plan, *, search_path, session=None):
    return evaluate_jobs(root, search_path, [_helper_job(root, module, source, plan,
                                                        search_path=search_path)], session=session)[0]


def _bundle_job(root, project, placement, *, search_path, score_only=False):
    """Generate and check all files of a no-new-import placement together."""
    from .graph import topological_order
    from .replacement import bundle_score, retained_modules
    root = Path(root).resolve()
    modules = project.qualification_modules()
    graph = project.graph(modules)
    host, helper = placement["host"], placement["helper"]
    owners, plan = placement["members"], placement["sourcePlan"]
    members = [m["name"] for m in plan["members"]]
    result = {"kind": "helper-bundle", "host": host, "helper": helper, "members": members,
              "acceptanceEvidence": False, "heartbeats": "unmeasured"}
    edited_modules = sorted(set(owners.values()) | {host})
    env = dict(os.environ, LEAN_PATH=search_path)
    with tempfile.TemporaryDirectory(prefix="lean-helper-bundle-") as directory:
        scratch = Path(directory)
        try:
            if (len(edited_modules) < 2 or not set(edited_modules) <= modules.keys()
                    or any(not NAME.fullmatch(n) for n in [host, helper, *members, *edited_modules])
                    or set(members) != set(owners)):
                raise ValueError("unsupported helper bundle placement")
            retained = retained_modules(graph, edited_modules)
            order = [n for n in topological_order(graph) if n in retained]
            sources = {n: project.read_source(modules[n].path).encode("utf-8") for n in retained}
            edits, candidates, old_scores, new_scores = [], {}, {}, {}
            requests, parts = [], []
            for n in edited_modules:
                source = sources[n]
                part = {**plan, "members": [m for m in plan["members"] if owners[m["name"]] == n]}
                source_file = scratch / (n + ".lean")
                source_file.write_bytes(source)
                plan_file = scratch / (n + ".json")
                plan_file.write_text(json.dumps(part), encoding="utf-8")
                requests.append((n, ("--helper-part-preview", str(source_file), str(plan_file),
                                     "host" if n == host else "member")))
                parts.append(part)
            replies = yield requests
            for n, part, reply in zip(edited_modules, parts, replies):
                source = sources[n]
                row = score_reply(reply)
                if (row.get("helper") != helper or row.get("members") != [m["name"] for m in part["members"]]
                        or row.get("parseOnly") is not True or row.get("acceptanceEvidence") is not False
                        or row.get("heartbeats") != "unmeasured"):
                    raise ValueError("invalid helper bundle preview identity")
                if row.get("status") == "unsupported":
                    return {**result, "status": "unsupported", "reason": n + ": " + row["reason"]}
                old, new = _rank(row["before"]), _rank(row["after"])
                if row.get("status") != ("improving" if new < old else "not-improving"):
                    raise ValueError("inconsistent helper part rank")
                edited = row["source"].encode("utf-8")
                path = modules[n].path.relative_to(root).as_posix()
                old_scores[n], new_scores[n] = row["before"], row["after"]
                candidates[n] = edited
                edits.append({"module": n, "path": path, "startByte": 0, "endByte": len(source),
                              "replacement": edited.decode("utf-8"),
                              "sourceSha256": hashlib.sha256(source).hexdigest(),
                              "candidateSha256": hashlib.sha256(edited).hexdigest()})
            before_score, after_score = bundle_score(old_scores), bundle_score(new_scores)
            result.update(before=before_score, after=after_score,
                          beforeScores=old_scores, afterScores=new_scores)
            if _rank(after_score) >= _rank(before_score):
                return {**result, "status": "not-improving"}
            if score_only:
                return {**result, "status": "scored-improving", "edits": edits,
                        "affectedQualification": "required"}
            before, after = scratch / "before", scratch / "after"
            for i, n in enumerate(order):
                compile_baseline(replies, compile_variant, root, env, before, modules[n], sources[n],
                                 preceding=tuple(order[:i]))
            candidate_env = dict(env, LEAN_PATH=os.pathsep.join([str(after), search_path]))
            for n in order:
                compile_variant(root, candidate_env, after, modules[n], candidates.get(n, sources[n]))
            proof = compare_bundle(root, env, before, after, host, helper, members, retained)
            patch = "".join("".join(difflib.unified_diff(
                sources[e["module"]].decode("utf-8").splitlines(keepends=True),
                candidates[e["module"]].decode("utf-8").splitlines(keepends=True),
                fromfile="a/" + e["path"], tofile="b/" + e["path"])) for e in edits)
            return {**result, "status": "module-checked", "edits": edits, "comparison": proof,
                    "patch": patch, "affectedQualification": "required"}
        except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.TimeoutExpired) as exc:
            return {**result, "status": "not-verified", "reason": str(exc)[-8000:]}


def preview_bundle(root, project, placement, *, search_path, session=None):
    return evaluate_jobs(root, search_path, [_bundle_job(root, project, placement,
                                                        search_path=search_path)], session=session)[0]


def helper_jobs(root, project, report, limit, *, search_path, score_only=False):
    """Select bounded same-module plans from the existing discovery report."""
    if type(limit) is not int or limit <= 0 or not report.get("propose"):
        raise ValueError("helper previews require --propose and a positive limit")
    modules = project.qualification_modules()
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
    jobs = []
    for key in sorted(entries)[:limit]:
        module = modules[key[0]]
        source = project.read_source(module.path).encode("utf-8")
        jobs.append(_helper_job(root, module, source, entries[key],
                                search_path=search_path, score_only=score_only))
    from .helper_placement import cross_module_placements
    placements = cross_module_placements(project, report, limit)
    for placement in placements["rows"]:
        if placement["status"] == "placement-candidate":
            jobs.append(_bundle_job(root, project, placement, search_path=search_path, score_only=score_only))
    return len(entries) + placements["eligible"], jobs, placements


def helper_previews(root, project, report, limit, *, search_path=None, session=None):
    if search_path is None:
        search_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                              cwd=root, text=True).strip()
    eligible, jobs, placements = helper_jobs(root, project, report, limit, search_path=search_path)
    return {"kind": "advisory-helper-descent", "eligible": eligible, "limit": limit,
            "rows": evaluate_jobs(root, search_path, jobs, session=session),
            "crossModulePlacements": placements, "acceptanceEvidence": False}
