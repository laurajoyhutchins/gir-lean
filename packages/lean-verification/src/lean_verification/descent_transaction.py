"""Bounded source-replacement descent using the existing replay engine."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


class CandidateRejected(ValueError):
    """A valid qualified observation rules out this replacement."""


def _git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True)


def _sha(data):
    return hashlib.sha256(data).hexdigest()


def _clean(root):
    if _git(root, "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("source descent requires a clean committed checkout")
    return _git(root, "rev-parse", "HEAD^{commit}").strip()


def _edit(root, row):
    """Validate one tracked source edit without writing anything."""
    path = root / row["path"]
    if (not path.is_relative_to(root) or path.resolve() != path or not path.is_file()
            or path.suffix != ".lean"):
        raise ValueError("unsupported candidate source path")
    relative = path.relative_to(root).as_posix()
    if _git(root, "ls-files", "--", relative).splitlines() != [relative]:
        raise ValueError("candidate source must be tracked")
    data = path.read_bytes()
    if _sha(data) != row["sourceSha256"]:
        raise ValueError("candidate source changed since preview")
    start, stop = row["startByte"], row["endByte"]
    if type(start) is not int or type(stop) is not int or not 0 <= start < stop <= len(data):
        raise ValueError("invalid source edit bounds")
    edited = data[:start] + row["replacement"].encode("utf-8") + data[stop:]
    edited.decode("utf-8")
    if _sha(edited) != row["candidateSha256"]:
        raise ValueError("candidate edit digest mismatch")
    return relative, edited


def _source_edits(row):
    if row.get("kind") == "helper-bundle":
        edits = row["edits"]
        if not isinstance(edits, list) or len(edits) < 2:
            raise ValueError("bundle requires multiple source edits")
    else:
        edits = [row]
    if (len({e["path"] for e in edits}) != len(edits)
            or len({e["module"] for e in edits}) != len(edits)):
        raise ValueError("duplicate source edit path or module")
    if row.get("kind") == "helper-bundle" and row["host"] not in {e["module"] for e in edits}:
        raise ValueError("bundle host must be edited")
    return edits


def _prepare_edits(root, row, *, ranked=False):
    """Validate every source hash and edit before modifying the worktree."""
    from .descent import _rank
    benchmark = row.get("benchmark")
    expected = "scored-improving" if ranked else "module-checked"
    if benchmark is not None:
        from .runtime_benchmark import validate_spec
        if not ranked or row.get("kind") != "rewrite" or validate_spec(benchmark)["module"] != row["module"]:
            raise ValueError("invalid runtime descent candidate")
        expected = "scored-benchmark"
    if row.get("status") != expected:
        raise ValueError("candidate has not passed the required source preview")
    old, new = _rank(row["before"]), _rank(row["after"])
    if benchmark is None and new >= old:
        raise ValueError("candidate does not strictly improve the structural score")
    edits = dict(_edit(root, edit) for edit in _source_edits(row))
    if len(edits) != len(_source_edits(row)):
        raise ValueError("duplicate resolved source edit")
    return edits


def _seed_packages(root, checkout):
    """Copy rather than link mutable external preparation state."""
    source = root / ".lake/packages"
    if not source.exists():
        return
    if source.resolve() != source:
        raise ValueError("redirected package cache")
    for directory, children, files in os.walk(source, followlinks=False):
        for name in children + files:
            path = Path(directory) / name
            if path.is_symlink() or (name == ".git" and path.is_file()):
                raise ValueError("linked package cache is not safe for isolated qualification")
    target = checkout / ".lake/packages"
    target.parent.mkdir(parents=True, exist_ok=True)
    if sys.platform.startswith("linux") and shutil.which("cp"):
        subprocess.run(["cp", "-a", "--reflink=auto", str(source), str(target)], check=True)
    else:
        shutil.copytree(source, target)


def _identity(row):
    kind = row.get("kind", "exact")
    if kind == "exact":
        return kind, {"target": row["target"], "representative": row["representative"]}
    if kind == "rewrite":
        return kind, {"target": row["target"]}
    if kind == "helper":
        return kind, {"helper": row["helper"], "members": row["members"]}
    if kind == "helper-bundle":
        return kind, {"host": row["host"], "helper": row["helper"], "members": row["members"]}
    raise ValueError("unsupported replacement kind")


def _validate_pair(row, before, after):
    kind, identity = _identity(row)
    if kind == "helper-bundle":
        from .replacement import validate_bundle_pair
        return validate_bundle_pair(row, before, after)
    from .descent import _rank
    for observation, checksum in ((before, row["sourceSha256"]), (after, row["candidateSha256"])):
        if (observation.get("kind", "exact") != kind
                or observation.get("targetModule") != row["module"]
                or any(observation.get(k) != v for k, v in identity.items())
                or observation.get("sourceSha256") != checksum
                or observation.get("acceptanceEvidence") is not False
                or not all(isinstance(observation.get(k), str) and observation[k]
                           for k in ("moduleKey", "externalEnvironment"))
                or not isinstance(observation.get("dependencyKeys"), dict)
                or not all(isinstance(k, str) and isinstance(v, str) and v
                           for k, v in observation["dependencyKeys"].items())):
            raise ValueError("replacement observation does not bind the candidate")
    for key in ("externalEnvironment", "dependencyKeys"):
        if before[key] != after[key]:
            raise ValueError("qualification environment changed: " + key)
    if before["moduleKey"] == after["moduleKey"]:
        raise ValueError("candidate did not acquire a new module identity")
    if kind == "exact":
        for observation in (before, after):
            if (not all(isinstance(observation.get(k), str) and observation[k]
                        for k in ("representativeModule", "representativeKey"))
                    or not isinstance(observation.get("axioms"), list)
                    or not all(isinstance(a, str) for a in observation["axioms"])):
                raise ValueError("invalid alias observation")
        for key in ("representativeModule", "representativeKey"):
            if before[key] != after[key]:
                raise ValueError("qualification environment changed: " + key)
        if not set(after["axioms"]) <= set(before["axioms"]):
            raise CandidateRejected("candidate adds axiom dependencies")
    else:
        expected = {"status": "kernel-checked", "module": row["module"],
                    **identity, "acceptanceEvidence": False}
        if (not isinstance(before.get("baselineObjects"), dict) or not before["baselineObjects"]
                or after.get("baselineModuleKey") != before["moduleKey"]
                or after.get("comparison") != expected):
            raise ValueError(f"missing qualified {kind} round-trip comparison")

    old, new = _rank(before["sourceScore"]), _rank(after["sourceScore"])
    benchmark = row.get("benchmark")
    if benchmark is not None:
        from .runtime_benchmark import improves
        if kind != "rewrite" or before.get("benchmark") != benchmark or after.get("benchmark") != benchmark:
            raise ValueError("qualified benchmark identity changed")
        if not improves(after.get("runtimeComparison"), benchmark, before["moduleKey"], after["moduleKey"]):
            raise CandidateRejected("candidate does not improve the qualified runtime workload")
    elif new >= old:
        raise CandidateRejected("candidate is not strictly improving in the qualified environment")


def _qualify(checkout, row, bank, prior, output, *, gir, discovery=None, baseline=None):
    # GIR must use its own adapter, including fixtures and blueprint checks.
    if gir:
        command = [sys.executable, str(checkout / "scripts/verify.py"), "incremental"]
    else:
        command = [sys.executable, "-c", "from lean_verification.cli import main; main()",
                   "--root", str(checkout), "incremental"]
    env = dict(os.environ)
    engine = Path(__file__).resolve().parents[1]
    # Import the same engine used by the caller, not a stale installed copy.
    env["PYTHONPATH"] = os.pathsep.join([str(engine), env.get("PYTHONPATH", "")])
    kind, identity = _identity(row)
    if kind == "helper-bundle":
        request = {"kind": kind, **identity, "sourceHashes": {
            e["module"]: _sha((checkout / e["path"]).read_bytes()) for e in _source_edits(row)},
            "baseline": str(baseline) if baseline is not None else None}
    else:
        request = {"kind": kind, "module": row["module"], **identity,
                   "sourceSha256": _sha((checkout / row["path"]).read_bytes())}
        if kind in {"helper", "rewrite"}:
            request["baseline"] = str(baseline) if baseline is not None else None
        if row.get("benchmark") is not None:
            request["benchmark"] = row["benchmark"]
    request_file = output.with_suffix(".request.json")
    with request_file.open("x", encoding="utf-8") as stream:
        json.dump(request, stream)
    command += ["--cache", str(bank), "--replacement-check", str(request_file), str(output)]
    if discovery is not None:
        command += ["--descent-discovery", *map(str, discovery)]
    if prior.is_dir():
        command += ["--evidence-from", str(prior)]
    subprocess.run(command, cwd=checkout, env=env, stdout=sys.stderr, check=True)
    return json.loads(output.read_text(encoding="utf-8"))


def qualify_best(root, previews, *, evidence_from, gir=False, adopt_branch=None,
                 steps=1, scope=None):
    """Bounded descent in one detached worktree and one receipt bank.

    Each new round uses candidates discovered against the preceding qualified
    replay objects, never the original checkout's stale Lake artifacts. Ranked
    previews defer compilation to replay and try the next scored candidate on
    a failed candidate replay, using a freshly seeded detached checkout. An
    invalid baseline, invalid observation or exhausted round prevents adoption.
    """
    from .descent import _rank
    root = Path(root).resolve()
    if type(steps) is not int or steps <= 0:
        raise ValueError("descent steps must be positive")
    if steps > 1 and (not scope or not (previews.get("limit", 0) + previews.get("helperLimit", 0))):
        raise ValueError("multi-step descent requires a discovery scope and preview limit")
    if os.getenv("GITHUB_ACTIONS") == "true":
        raise ValueError("descent transactions are local-only")
    revision = _clean(root)
    ref = None
    if adopt_branch is not None:
        ref = "refs/heads/" + adopt_branch
        _git(root, "check-ref-format", ref)
        exists = subprocess.run(["git", "-C", str(root), "show-ref", "--verify", "--quiet", ref],
                                check=False).returncode
        if exists != 1:
            raise ValueError("adoption requires a new branch name")

    ranked = previews.get("scoreOnly", False)
    if type(ranked) is not bool:
        raise ValueError("invalid preview qualification policy")

    if steps != 1 and any(r.get("benchmark") is not None for r in previews["rows"]):
        raise ValueError("runtime descent is a single-workload, single-step transaction")

    def eligible(report):
        status = "scored-improving" if ranked else "module-checked"
        return [r for r in report["rows"] if r["status"] == status
                or (ranked and r["status"] == "scored-benchmark" and r.get("benchmark") is not None)]

    def order(r):
        old, new = _rank(r["before"]), _rank(r["after"])
        kind, identity = _identity(r)
        return (new[0]-old[0], new[1]-old[1], r.get("module", r.get("host")), kind,
                json.dumps(identity, sort_keys=True))

    if not eligible(previews):
        return {"status": "no-improving-candidate", "baseCommit": revision,
                "stopReason": "no-improving-preview", "iterations": []}
    prior = Path(evidence_from).resolve()
    with tempfile.TemporaryDirectory(prefix="lean-source-descent-") as directory:
        scratch = Path(directory)
        checkout = scratch / "checkout"
        bank = scratch / "evidence"
        _git(root, "-c", "core.hooksPath=/dev/null", "worktree", "add", "--detach", str(checkout), revision)
        try:
            _seed_packages(root, checkout)
            request = scratch / "discovery.json"
            if steps > 1:
                discovery_request = {"modules": sorted(set(scope)), "limit": previews["limit"]}
                if previews.get("helperLimit", 0):
                    discovery_request["helperLimit"] = previews["helperLimit"]
                if ranked:
                    discovery_request["scoreOnly"] = True
                request.write_text(json.dumps(discovery_request), encoding="utf-8")
            current = revision
            history = []
            rejected = []
            stop = "step-limit"
            report = previews
            for index in range(steps):
                choices = eligible(report)
                if not choices:
                    stop = "no-improving-preview"
                    break
                ranked_choices = sorted(choices, key=order)
                for attempt, row in enumerate(ranked_choices):
                    suffix = f"{index}-{attempt}" if ranked else str(index)
                    if _clean(checkout) != current:
                        raise ValueError("qualification worktree changed")
                    edits = _prepare_edits(checkout, row, ranked=ranked)
                    before_path = scratch / f"before-{suffix}.json"
                    before = _qualify(checkout, row, bank, prior, before_path, gir=gir)
                    if _clean(checkout) != current:
                        raise ValueError("baseline qualification changed tracked inputs")
                    if _prepare_edits(checkout, row, ranked=ranked) != edits:
                        raise ValueError("source edits changed during baseline qualification")
                    for relative, edited in edits.items():
                        (checkout / relative).write_bytes(edited)
                    _git(checkout, "add", "--", *sorted(edits))
                    _git(checkout, "-c", "user.name=Lean verification", "-c", "user.email=verification@localhost",
                         "-c", "core.hooksPath=/dev/null", "-c", "commit.gpgsign=false",
                         "commit", "--no-verify", "-m", "Qualify source replacement")
                    candidate = _clean(checkout)
                    if _git(checkout, "diff", "--name-only", "-z", current, candidate).rstrip("\0").split("\0") != sorted(edits):
                        raise ValueError("unexpected candidate commit changes")
                    for relative, edited in edits.items():
                        committed = subprocess.check_output(["git", "-C", str(checkout), "show", candidate + ":" + relative])
                        if committed != edited:
                            raise ValueError("Git filter altered candidate bytes")
                    next_report = scratch / f"discovery-{suffix}.json"
                    kwargs = {"discovery": (request, next_report)} if index + 1 < steps else {}
                    if _identity(row)[0] in {"helper", "helper-bundle", "rewrite"}:
                        kwargs["baseline"] = before_path
                    try:
                        after = _qualify(checkout, row, bank, prior,
                                         scratch / f"after-{suffix}.json", gir=gir, **kwargs)
                        if _clean(checkout) != candidate:
                            raise ValueError("candidate qualification changed tracked inputs")
                        _validate_pair(row, before, after)
                    except (subprocess.CalledProcessError, CandidateRejected) as exc:
                        if not ranked:
                            raise
                        # Do not infer a mathematical failure from an exit code.
                        # A failed process may have modified ignored artifacts.
                        # Discard its entire worktree before attempting another.
                        if _clean(checkout) != candidate or _clean(root) != revision:
                            raise ValueError("failed candidate changed tracked inputs") from exc
                        kind, identity = _identity(row)
                        rejected.append({"round": index, "attempt": attempt, "kind": kind,
                                         **identity, "candidateCommit": candidate,
                                         **({"status": "candidate-replay-failed", "exitCode": exc.returncode}
                                        if isinstance(exc, subprocess.CalledProcessError) else
                                        {"status": "qualified-replacement-rejected", "reason": str(exc)})})
                        _git(root, "worktree", "remove", "--force", str(checkout))
                        _git(root, "-c", "core.hooksPath=/dev/null", "worktree", "add",
                             "--detach", str(checkout), current)
                        _seed_packages(root, checkout)
                        continue
                    history.append({"baseCommit": current, "candidateCommit": candidate,
                                    "candidate": row, "before": before, "after": after})
                    current = candidate
                    if "discovery" in kwargs:
                        report = json.loads(next_report.read_text(encoding="utf-8"))
                        if (report.get("kind") != "advisory-source-descent"
                                or report.get("acceptanceEvidence") is not False
                                or not isinstance(after.get("sourceKey"), str)
                                or report.get("sourceKey") != after["sourceKey"]
                                or report.get("modules") != sorted(set(scope))
                                or report.get("limit") != previews["limit"]
                                or report.get("helperLimit", 0) != previews.get("helperLimit", 0)
                                or report.get("scoreOnly", False) is not ranked
                                or not isinstance(report.get("rows"), list)):
                            raise ValueError("invalid qualified rediscovery report")
                    break
                else:
                    if _clean(root) != revision:
                        raise ValueError("original checkout changed during qualification")
                    # All-or-nothing branch adoption, even after earlier rounds.
                    return {"status": "no-qualified-candidate", "baseCommit": revision,
                            "stopReason": "candidate-replays-exhausted", "iterations": history,
                            "rejectedAttempts": rejected, "adopted": False}
            if _clean(root) != revision:
                raise ValueError("original checkout changed during qualification")
            patch = _git(checkout, "diff", "--binary", "--no-ext-diff", "--no-textconv", revision, current)
            if ref is not None:
                # Compare-and-create: never overwrite an existing branch.
                _git(root, "update-ref", ref, current, "0" * len(current))
            # Keep the single-transaction fields for callers of the previous API.
            return {**history[-1], "status": "incrementally-qualified-preview", "baseCommit": revision,
                    "candidateCommit": current, "iterations": history, "stopReason": stop,
                    "patch": patch, "adopted": ref is not None, "adoptedBranch": adopt_branch,
                    "rejectedAttempts": rejected,
                    "standaloneQualification": False}
        finally:
            if checkout.exists():
                _git(root, "worktree", "remove", "--force", str(checkout))
