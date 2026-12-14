"""Exact-tree hosted evidence; missing or ambiguous evidence never skips replay."""
import argparse
import io
import json
import os
from pathlib import Path
import subprocess
import zipfile
from .project import ROOT

# Preserve discovery of historical focused runs during the migration.
WORKFLOWS = {"full": "kernel.yml", "focused": "complexity-focused.yml"}
ROUTES = {
    "full": {".github/workflows/kernel.yml": "kernel"},
    "focused": {".github/workflows/kernel.yml": "incremental",
                ".github/workflows/complexity-focused.yml": "kernel"},
}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def make_receipt(mode, run_id, attempt):
    commit, base, head = git("rev-list", "--parents", "-n", "1", "HEAD").split()
    return {"schema": 1, "mode": mode, "run_id": int(run_id),
            "attempt": int(attempt), "commit": commit,
            "base": base, "head": head, "tree": git("rev-parse", "HEAD^{tree}")}


def matches(receipt, run, jobs, base, head, tree, required):
    """A skipped kernel job is not evidence, even if the workflow is green."""
    mode = receipt.get("mode")
    job_name = ROUTES.get(mode, {}).get(run.get("path"))
    return (receipt.get("schema") == 1
            and mode in WORKFLOWS
            and (required != "full" or mode == "full")
            and job_name is not None
            and run.get("event") == "pull_request"
            and run.get("head_sha") == head
            and run.get("status") == "completed"
            and run.get("conclusion") == "success"
            and receipt.get("run_id") == run.get("id")
            and receipt.get("attempt") == run.get("run_attempt")
            and receipt.get("base") == base
            and receipt.get("head") == head
            and receipt.get("tree") == tree
            and any(j.get("name") == job_name and j.get("conclusion") == "success"
                    and j.get("status") == "completed" for j in jobs))


def decode_receipt(data):
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        if archive.namelist() != ["qualification.json"]:
            raise ValueError("unexpected receipt archive")
        if archive.getinfo("qualification.json").file_size > 8192:
            raise ValueError("oversized receipt")
        value = json.loads(archive.read("qualification.json"))
        if not isinstance(value, dict):
            raise ValueError("invalid receipt")
        return value


def api(repo, endpoint):
    return subprocess.check_output(["gh", "api", f"repos/{repo}/{endpoint}"],
                                   cwd=ROOT, timeout=10, stderr=subprocess.DEVNULL)


def find_merge_receipt(before, commit, required):
    # Only an ordinary two-parent merge from the previous main revision can
    # inherit focused evidence. Squash/rebase/direct pushes replay fully.
    if os.environ.get("GITHUB_EVENT_NAME") != "push" or os.environ.get("GITHUB_REF") != "refs/heads/main":
        return None
    repo = os.environ.get("GITHUB_REPOSITORY")
    if not repo:
        return None
    try:
        parts = git("rev-list", "--parents", "-n", "1", commit).split()
        if len(parts) != 3 or parts[1] != before:
            return None
        base, head = parts[1:]
        tree = git("rev-parse", commit + "^{tree}")
    except (OSError, subprocess.SubprocessError, ValueError, KeyError,
            TypeError) as exc:
        print(f"Merge identity unavailable; full qualification required ({type(exc).__name__}).")
        return None

    errors = (OSError, subprocess.SubprocessError, ValueError, KeyError,
              TypeError, AttributeError, zipfile.BadZipFile)
    for mode, workflow in WORKFLOWS.items():
        if required == "full" and mode != "full":
            continue
        try:
            runs = json.loads(api(repo, f"actions/workflows/{workflow}/runs?event=pull_request&head_sha={head}&status=success&per_page=10"))["workflow_runs"]
        except errors as exc:
            print(f"Cannot list {mode} receipt candidates ({type(exc).__name__}); checking other routes.")
            continue
        for run in runs:
            try:
                if (run.get("head_repository") or {}).get("full_name") != repo:
                    continue  # never promote fork-produced evidence
                rid, attempt = run["id"], run["run_attempt"]
                artifacts = json.loads(api(repo, f"actions/runs/{rid}/artifacts?per_page=100"))["artifacts"]
                for item in artifacts:
                    if item["name"] != f"gir-qualification-{attempt}" or item["expired"]:
                        continue
                    try:
                        receipt = decode_receipt(api(repo, f"actions/artifacts/{item['id']}/zip"))
                        jobs = json.loads(api(repo, f"actions/runs/{rid}/attempts/{attempt}/jobs?per_page=100"))["jobs"]
                        if matches(receipt, run, jobs, base, head, tree, required):
                            return receipt
                    except errors as exc:
                        print(f"Receipt candidate unavailable ({type(exc).__name__}); checking remaining candidates.")
            except errors as exc:
                print(f"Run receipt unavailable ({type(exc).__name__}); checking remaining runs.")
    print("No exact successful receipt found; full qualification required.")
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=WORKFLOWS)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if os.environ.get("GITHUB_EVENT_NAME") != "pull_request":
        raise SystemExit("Receipts are emitted by successful PR proof jobs only")
    receipt = make_receipt(args.mode, os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"])
    args.out.write_text(json.dumps(receipt, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
