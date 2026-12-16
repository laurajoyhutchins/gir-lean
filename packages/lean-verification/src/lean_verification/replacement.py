"""Observe a source replacement in the ordinary qualified replay environment.

The transaction owns the private observation directory. A helper baseline
retains only the changed module's checked objects, not another build tree.
"""
import json
import os
from pathlib import Path
import re
import shutil

from .graph import reachable, reverse_graph
from .inspection import NAME
from .replay_cache import artifact_files, digest, file_hash


def request_identity(request):
    if not isinstance(request, dict):
        raise ValueError("invalid replacement request")
    kind = request.get("kind")
    if kind == "helper-bundle":
        if set(request) != {"kind", "host", "helper", "members", "sourceHashes", "baseline"}:
            raise ValueError("invalid helper bundle fields")
        sources = request["sourceHashes"]
        members = request["members"]
        if (not isinstance(sources, dict) or len(sources) < 2 or request["host"] not in sources
                or not isinstance(members, list) or not 2 <= len(members) <= 8
                or not all(isinstance(n, str) and NAME.fullmatch(n)
                           for n in [request["host"], request["helper"], *sources, *members])
                or len(set(members)) != len(members) or request["helper"] in members
                or not all(isinstance(h, str) and re.fullmatch(r"[0-9a-f]{64}", h) for h in sources.values())
                or (request["baseline"] is not None and not isinstance(request["baseline"], str))):
            raise ValueError("invalid helper bundle request")
        return {k: request[k] for k in ("host", "helper", "members")}
    common = {"kind", "module", "sourceSha256"}
    fields = {"exact": {"target", "representative"}, "helper": {"helper", "members", "baseline"},
              "rewrite": {"target", "baseline"}}.get(kind, set())
    if kind == "rewrite" and "benchmark" in request:
        from .runtime_benchmark import validate_spec
        if validate_spec(request["benchmark"])["module"] != request.get("module"):
            raise ValueError("benchmark must target the rewritten module")
        common.add("benchmark")
    if kind not in {"exact", "helper", "rewrite"} or set(request) != common | fields:
        raise ValueError("invalid replacement request fields")
    if not isinstance(request["sourceSha256"], str) or not re.fullmatch(r"[0-9a-f]{64}", request["sourceSha256"]):
        raise ValueError("invalid replacement source digest")
    names = [request["module"]]
    if kind == "exact":
        names += [request["target"], request["representative"]]
    elif kind == "rewrite":
        names.append(request["target"])
        if request["baseline"] is not None and not isinstance(request["baseline"], str):
            raise ValueError("invalid rewrite baseline")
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
    return {k: request[k] for k in fields - {"baseline"}}


def _objects(root, module):
    return {p.relative_to(root).as_posix(): file_hash(p) for p in artifact_files(root, module)}


def _bundle_objects(root, modules):
    result = {}
    for module in modules:
        files = _objects(root, module)
        if module.replace(".", "/") + ".olean" not in files:
            raise ValueError("missing qualified module object: " + module)
        result.update(files)
    return result


def _retain_objects(out, snapshot, modules):
    snapshot.mkdir()
    objects = _bundle_objects(out, modules)
    for relative in objects:
        target = snapshot / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(out / relative, target)
    if _bundle_objects(snapshot, modules) != objects:
        raise ValueError("baseline object copy changed")
    return objects


def _baseline_path(request, destination):
    path = Path(request["baseline"])
    if (not path.is_absolute() or path.resolve() != path
            or path.parent != destination.parent or path == destination):
        raise ValueError("invalid private baseline observation path")
    return path


def bundle_score(scores):
    from .descent import _rank
    if not scores:
        raise ValueError("empty module score collection")
    for score in scores.values():
        _rank(score)
    return {k: sum(score[k] for score in scores.values()) for k in next(iter(scores.values()))}


def retained_modules(graph, edited):
    """Keep changed objects and every affected intermediary imported by them."""
    return sorted(reachable(graph, edited) & reachable(reverse_graph(graph), edited))


def observe_bundle(root, env, out, modules, graph, keys, manifest, external_key, cache, request, destination):
    from .descent import score_source
    from .helper_descent import compare_bundle
    identity = request_identity(request)
    sources = request["sourceHashes"]
    if not sources.keys() <= modules.keys():
        raise ValueError("bundle outside qualification scope")
    paths = {n: modules[n].path for n in sources}
    for n, path in paths.items():
        if manifest.files[path.relative_to(root).as_posix()] != sources[n] or file_hash(path) != sources[n]:
            raise ValueError("qualified source differs from requested bundle: " + n)
    retained = retained_modules(graph, sources)
    boundary = {d: keys[d] for n in retained for d in graph[n] if d not in retained}
    row = {"kind": "helper-bundle", **identity, "sourceHashes": sources, "sourceKey": manifest.source_key,
           "moduleKeys": {n: keys[n] for n in retained}, "retainedModules": retained,
           "dependencyKeys": boundary, "externalEnvironment": digest(external_key),
           "freshModules": len(cache.missing), "reusedModules": len(cache.valid), "acceptanceEvidence": False}
    if request["baseline"] is None:
        snapshot = destination.with_suffix(".objects")
        row["baselineObjects"] = _retain_objects(out, snapshot, retained)
        saved_sources = destination.with_suffix(".sources")
        saved_sources.mkdir()
        for n, path in paths.items():
            target = saved_sources / (n + ".lean")
            shutil.copyfile(path, target)
            if file_hash(target) != sources[n]:
                raise ValueError("baseline source copy changed")
        scores = {n: score_source(root, env, p) for n, p in paths.items()}
        return {**row, "sourceScores": scores, "sourceScore": bundle_score(scores)}
    baseline_path = _baseline_path(request, destination)
    baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
    for key in ("kind", "host", "helper", "members", "retainedModules", "dependencyKeys", "externalEnvironment"):
        if baseline.get(key) != row[key]:
            raise ValueError("bundle baseline identity changed: " + key)
    if baseline.get("acceptanceEvidence") is not False or set(baseline.get("sourceHashes", {})) != set(sources):
        raise ValueError("invalid bundle baseline observation")
    snapshot = baseline_path.with_suffix(".objects")
    if _bundle_objects(snapshot, retained) != baseline.get("baselineObjects"):
        raise ValueError("qualified bundle baseline objects changed")
    saved_sources = baseline_path.with_suffix(".sources")
    for n in sources:
        if file_hash(saved_sources / (n + ".lean")) != baseline["sourceHashes"][n]:
            raise ValueError("qualified bundle baseline source changed")
    proof = compare_bundle(root, env, snapshot, out, identity["host"], identity["helper"], identity["members"], retained)
    # Score both variants against the identical baseline imported vocabulary.
    # In particular, the new helper must not change the metric's dictionary.
    baseline_env = dict(env, LEAN_PATH=os.pathsep.join([str(snapshot), env["LEAN_PATH"]]))
    old = {n: score_source(root, baseline_env, saved_sources / (n + ".lean")) for n in sources}
    scores = {n: score_source(root, baseline_env, p) for n, p in paths.items()}
    if old != baseline.get("sourceScores"):
        raise ValueError("baseline source score changed")
    return {**row, "sourceScores": scores, "sourceScore": bundle_score(scores),
            "baselineModuleKeys": baseline["moduleKeys"], "comparison": proof}


def validate_bundle_pair(candidate, before, after):
    """A multi-file edit has one strict score comparison and one semantic gate."""
    from .descent import _rank
    for obs, digest_field in ((before, "sourceSha256"), (after, "candidateSha256")):
        expected_hashes = {edit["module"]: edit[digest_field] for edit in candidate["edits"]}
        if (obs.get("kind") != "helper-bundle" or obs.get("sourceHashes") != expected_hashes
                or any(obs.get(k) != candidate[k] for k in ("host", "helper", "members"))
                or obs.get("acceptanceEvidence") is not False or set(obs.get("sourceScores", {})) != set(expected_hashes)
                or obs.get("sourceScore") != bundle_score(obs["sourceScores"])
                or not isinstance(obs.get("retainedModules"), list)
                or obs["retainedModules"] != sorted(set(obs["retainedModules"]))
                or not set(expected_hashes) <= set(obs["retainedModules"])
                or set(obs.get("moduleKeys", {})) != set(obs["retainedModules"])
                or not all(isinstance(v, str) and v for v in obs["moduleKeys"].values())
                or not isinstance(obs.get("dependencyKeys"), dict)
                or not isinstance(obs.get("externalEnvironment"), str)):
            raise ValueError("bundle observation does not bind source edits")
    for key in ("retainedModules", "dependencyKeys", "externalEnvironment"):
        if before[key] != after[key]:
            raise ValueError("bundle qualification environment changed: " + key)
    if any(before["moduleKeys"][n] == after["moduleKeys"][n] for n in before["sourceHashes"]):
        raise ValueError("edited module did not acquire a new identity")
    expected = {"status": "kernel-checked", "host": candidate["host"], "helper": candidate["helper"],
                "members": candidate["members"], "retainedModules": before["retainedModules"],
                "acceptanceEvidence": False}
    if (not isinstance(before.get("baselineObjects"), dict) or not before["baselineObjects"]
            or after.get("baselineModuleKeys") != before["moduleKeys"] or after.get("comparison") != expected):
        raise ValueError("missing qualified bundle round-trip comparison")
    if _rank(after["sourceScore"]) >= _rank(before["sourceScore"]):
        from .descent_transaction import CandidateRejected
        raise CandidateRejected("bundle does not strictly improve the qualified structural score")


def observe(root, env, out, modules, graph, keys, manifest, external_key, cache, request, destination):
    """Run the kind-specific semantic check under one common observation schema."""
    from .descent import check_alias, score_source
    if request.get("kind") == "helper-bundle":
        return observe_bundle(root, env, out, modules, graph, keys, manifest, external_key, cache, request, destination)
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

    benchmark = request.get("benchmark")
    if benchmark is not None:
        from .runtime_benchmark import _source
        _source(root, manifest, benchmark)
        row["benchmark"] = benchmark
    if request["baseline"] is None:
        snapshot = destination.with_suffix(".objects")
        objects = _retain_objects(out, snapshot, [module])
        return {**row, "baselineObjects": objects}

    baseline_path = _baseline_path(request, destination)
    baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
    for key in ("kind", "targetModule", *identity, "dependencyKeys", "externalEnvironment"):
        if baseline.get(key) != row[key]:
            raise ValueError("helper baseline identity changed: " + key)
    if baseline.get("benchmark") != benchmark:
        raise ValueError("baseline benchmark identity changed")
    if baseline.get("acceptanceEvidence") is not False or baseline.get("moduleKey") == row["moduleKey"]:
        raise ValueError("invalid helper baseline observation")
    snapshot = baseline_path.with_suffix(".objects")
    objects = baseline.get("baselineObjects")
    if (not isinstance(objects, dict) or module.replace(".", "/") + ".olean" not in objects
            or _objects(snapshot, module) != objects):
        raise ValueError("qualified helper baseline objects changed")
    from .helper_descent import compare_helper, compare_rewrite
    if request["kind"] == "rewrite":
        proof = compare_rewrite(root, env, snapshot, out, module, identity["target"])
    else:
        proof = compare_helper(root, env, snapshot, out, module, identity["helper"], identity["members"])
    if benchmark is not None:
        from .runtime_benchmark import compare
        current_objects = _objects(out, module)
        row["runtimeComparison"] = compare(root, manifest, benchmark, env, snapshot, out,
                                            baseline["moduleKey"], row["moduleKey"])
        if _objects(snapshot, module) != objects or _objects(out, module) != current_objects:
            raise ValueError("qualified objects changed during runtime measurement")
    return {**row, "baselineModuleKey": baseline["moduleKey"], "comparison": proof}
