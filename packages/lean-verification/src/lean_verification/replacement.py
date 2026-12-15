"""Observe a source replacement in the ordinary qualified replay environment.

The transaction owns the private observation directory. A helper baseline
retains only the changed module's checked objects, not another build tree.
"""
import json
from pathlib import Path
import re
import shutil

from .inspection import NAME
from .replay_cache import artifact_files, digest, file_hash


def request_identity(request):
    if not isinstance(request, dict):
        raise ValueError("invalid replacement request")
    kind = request.get("kind")
    common = {"kind", "module", "sourceSha256"}
    fields = {"target", "representative"} if kind == "exact" else {"helper", "members", "baseline"}
    if kind not in {"exact", "helper"} or set(request) != common | fields:
        raise ValueError("invalid replacement request fields")
    if not isinstance(request["sourceSha256"], str) or not re.fullmatch(r"[0-9a-f]{64}", request["sourceSha256"]):
        raise ValueError("invalid replacement source digest")
    names = [request["module"]]
    if kind == "exact":
        names += [request["target"], request["representative"]]
    else:
        members = request["members"]
        if (not isinstance(members, list) or not 2 <= len(members) <= 8
                or not all(isinstance(n, str) for n in members)
                or len(set(members)) != len(members) or request["helper"] in members
                or (request["baseline"] is not None and not isinstance(request["baseline"], str))):
            raise ValueError("invalid helper request")
        names += [request["helper"], *members]
    if not all(isinstance(n, str) and NAME.fullmatch(n) for n in names):
        raise ValueError("unsupported replacement name")
    return {k: request[k] for k in (("target", "representative") if kind == "exact" else ("helper", "members"))}


def _objects(root, module):
    return {p.relative_to(root).as_posix(): file_hash(p) for p in artifact_files(root, module)}


def observe(root, env, out, modules, graph, keys, manifest, external_key, cache, request, destination):
    """Run the kind-specific semantic check under one common observation schema."""
    from .descent import check_alias, score_source
    identity = request_identity(request)
    module = request["module"]
    if module not in modules:
        raise ValueError("replacement target module outside qualification scope")
    source_path = modules[module].path.relative_to(root).as_posix()
    source_hash = manifest.files[source_path]
    if source_hash != request["sourceSha256"]:
        raise ValueError("qualified source differs from requested replacement")
    row = {"kind": request["kind"], "targetModule": module, **identity,
           "sourceSha256": source_hash, "sourceKey": manifest.source_key,
           "moduleKey": keys[module], "dependencyKeys": {d: keys[d] for d in graph[module]},
           "sourceScore": score_source(root, env, modules[module].path),
           "externalEnvironment": digest(external_key), "freshModules": len(cache.missing),
           "reusedModules": len(cache.valid), "acceptanceEvidence": False}
    if request["kind"] == "exact":
        alias = check_alias(root, env, out / "alias-probe", module, identity["target"], identity["representative"])
        owner = alias["representativeModule"]
        if owner not in keys:
            raise ValueError("alias representative outside qualification scope")
        return {**row, **alias, "representativeKey": keys[owner]}

    if request["baseline"] is None:
        snapshot = destination.with_suffix(".objects")
        snapshot.mkdir()
        objects = _objects(out, module)
        if module.replace(".", "/") + ".olean" not in objects:
            raise ValueError("missing qualified baseline object")
        for relative in objects:
            target = snapshot / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(out / relative, target)
        if _objects(snapshot, module) != objects:
            raise ValueError("baseline object copy changed")
        return {**row, "baselineObjects": objects}

    baseline_path = Path(request["baseline"])
    if (not baseline_path.is_absolute() or baseline_path.resolve() != baseline_path
            or baseline_path.parent != destination.parent or baseline_path == destination):
        raise ValueError("invalid private baseline observation path")
    baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
    for key in ("kind", "targetModule", "helper", "members", "dependencyKeys", "externalEnvironment"):
        if baseline.get(key) != row[key]:
            raise ValueError("helper baseline identity changed: " + key)
    if baseline.get("acceptanceEvidence") is not False or baseline.get("moduleKey") == row["moduleKey"]:
        raise ValueError("invalid helper baseline observation")
    snapshot = baseline_path.with_suffix(".objects")
    objects = baseline.get("baselineObjects")
    if (not isinstance(objects, dict) or module.replace(".", "/") + ".olean" not in objects
            or _objects(snapshot, module) != objects):
        raise ValueError("qualified helper baseline objects changed")
    from .helper_descent import compare_helper
    proof = compare_helper(root, env, snapshot, out, module, identity["helper"], identity["members"])
    return {**row, "baselineModuleKey": baseline["moduleKey"], "comparison": proof}
