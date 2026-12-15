"""Bounded exact-alias descent using the existing replay engine."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def _git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True)


def _sha(data):
    return hashlib.sha256(data).hexdigest()


def _clean(root):
    if _git(root, "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("source descent requires a clean committed checkout")
    return _git(root, "rev-parse", "HEAD^{commit}").strip()


def _edit(root, row):
    if row.get("status") != "module-checked":
        raise ValueError("candidate has not passed isolated module preview")
    from .descent import _rank
    if _rank(row["after"]) >= _rank(row["before"]):
        raise ValueError("candidate does not strictly improve the structural score")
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


def _validate_pair(row, before, after):
    for observation, digest in ((before, row["sourceSha256"]), (after, row["candidateSha256"])):
        if (observation.get("targetModule") != row["module"]
                or observation.get("target") != row["target"]
                or observation.get("representative") != row["representative"]
                or observation.get("sourceSha256") != digest
                or observation.get("acceptanceEvidence") is not False
                or not all(isinstance(observation.get(k), str) and observation[k]
                           for k in ("moduleKey", "representativeModule", "representativeKey", "externalEnvironment"))
                or not isinstance(observation.get("axioms"), list)
                or not all(isinstance(a, str) for a in observation["axioms"])):
            raise ValueError("alias observation does not bind the candidate")
    from .descent import _rank
    for observation in (before, after):
        if (not isinstance(observation.get("dependencyKeys"), dict)
                or not all(isinstance(k, str) and isinstance(v, str) and v
                           for k, v in observation["dependencyKeys"].items())):
            raise ValueError("invalid qualified dependency identities")
    if _rank(after["sourceScore"]) >= _rank(before["sourceScore"]):
        raise ValueError("candidate is not strictly improving in the qualified environment")
    for key in ("representativeModule", "representativeKey", "externalEnvironment", "dependencyKeys"):
        if before[key] != after[key]:
            raise ValueError("qualification environment changed: " + key)
    if before["moduleKey"] == after["moduleKey"]:
        raise ValueError("candidate did not acquire a new module identity")
    if not set(after["axioms"]) <= set(before["axioms"]):
        raise ValueError("candidate adds axiom dependencies")


def _qualify(checkout, row, bank, prior, output, *, gir, discovery=None):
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
    command += ["--cache", str(bank), "--alias-check", row["module"], row["target"],
                row["representative"], "--alias-out", str(output)]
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
    replay objects, never the original checkout's stale Lake artifacts. Any
    failed qualification aborts the entire invocation without branch adoption.
    """
    from .descent import _rank
    root = Path(root).resolve()
    if type(steps) is not int or steps <= 0:
        raise ValueError("descent steps must be positive")
    if steps > 1 and (not scope or not previews.get("limit")):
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

    def eligible(report):
        return [r for r in report["rows"] if r["status"] == "module-checked"]

    def order(r):
        old, new = _rank(r["before"]), _rank(r["after"])
        return (new[0]-old[0], new[1]-old[1], r["module"], r["target"], r["representative"])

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
                request.write_text(json.dumps({"modules": sorted(set(scope)),
                                               "limit": previews["limit"]}), encoding="utf-8")
            current = revision
            history = []
            stop = "step-limit"
            report = previews
            for index in range(steps):
                choices = eligible(report)
                if not choices:
                    stop = "no-improving-preview"
                    break
                row = min(choices, key=order)
                if _clean(checkout) != current:
                    raise ValueError("qualification worktree changed")
                relative, edited = _edit(checkout, row)
                before = _qualify(checkout, row, bank, prior,
                                  scratch / f"before-{index}.json", gir=gir)
                if _clean(checkout) != current:
                    raise ValueError("baseline qualification changed tracked inputs")
                (checkout / relative).write_bytes(edited)
                _git(checkout, "add", "--", relative)
                _git(checkout, "-c", "user.name=Lean verification", "-c", "user.email=verification@localhost",
                     "-c", "core.hooksPath=/dev/null", "-c", "commit.gpgsign=false",
                     "commit", "--no-verify", "-m", "Qualify exact alias replacement")
                candidate = _clean(checkout)
                if _git(checkout, "diff", "--name-only", current, candidate).splitlines() != [relative]:
                    raise ValueError("unexpected candidate commit changes")
                committed = subprocess.check_output(["git", "-C", str(checkout), "show", candidate + ":" + relative])
                if committed != edited:
                    raise ValueError("Git filter altered candidate bytes")
                next_report = scratch / f"discovery-{index}.json"
                kwargs = {"discovery": (request, next_report)} if index + 1 < steps else {}
                after = _qualify(checkout, row, bank, prior,
                                 scratch / f"after-{index}.json", gir=gir, **kwargs)
                if _clean(checkout) != candidate:
                    raise ValueError("candidate qualification changed tracked inputs")
                _validate_pair(row, before, after)
                history.append({"baseCommit": current, "candidateCommit": candidate,
                                "candidate": row, "before": before, "after": after})
                current = candidate
                if kwargs:
                    report = json.loads(next_report.read_text(encoding="utf-8"))
                    if (report.get("kind") != "advisory-source-descent"
                            or report.get("acceptanceEvidence") is not False
                            or not isinstance(after.get("sourceKey"), str)
                            or report.get("sourceKey") != after["sourceKey"]
                            or report.get("modules") != sorted(set(scope))
                            or report.get("limit") != previews["limit"]
                            or not isinstance(report.get("rows"), list)):
                        raise ValueError("invalid qualified rediscovery report")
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
                    "standaloneQualification": False}
        finally:
            _git(root, "worktree", "remove", "--force", str(checkout))
