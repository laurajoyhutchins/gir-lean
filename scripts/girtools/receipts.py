"""Canonical hosted qualification receipts; historical runs are archival."""
import argparse
import io
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile
from .project import ROOT
from .config import get
from lean_verification.certificates import certificate, valid_shape, decode_json, json_bytes
RECEIPT_NAME = "gir-qualification"
WORKFLOW = "kernel.yml"
JOBS = {"full": "kernel", "focused": "incremental"}
GATE = "GIR verification"
ERRORS = (OSError, subprocess.SubprocessError, ValueError, KeyError,
          TypeError, AttributeError, zipfile.BadZipFile)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def bank_name(attempt):
    return f"gir-replay-cache-{attempt}"


def make_receipt(mode, run_id, attempt):
    commit, base, head = git("rev-list", "--parents", "-n", "1", "HEAD").split()
    return certificate("qualification",
                       dict(commit=commit, base=base, head=head,
                            tree=git("rev-parse", "HEAD^{tree}")),
                       dict(mode=mode, run_id=int(run_id), attempt=int(attempt)))


def valid_receipt(receipt):
    if not valid_shape(receipt, "qualification",
                       {"commit", "base", "head", "tree"},
                       {"mode", "run_id", "attempt"}):
        return False
    subject, evidence = receipt["subject"], receipt["evidence"]
    return (isinstance(evidence["mode"], str) and evidence["mode"] in JOBS
            and all(type(evidence[k]) is int and evidence[k] > 0
                    for k in ("run_id", "attempt"))
            and all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{40}", v)
                    for v in subject.values()))


def matches(receipt, run, jobs, base, head, tree, required):
    """Accept only the current workflow, exact tree, selected job and gate."""
    if not valid_receipt(receipt) or required not in JOBS:
        return False
    subject, evidence = receipt["subject"], receipt["evidence"]
    mode = evidence["mode"]
    other = JOBS["focused" if mode == "full" else "full"]

    def completed(name, conclusion):
        selected = [j for j in jobs if j.get("name") == name]
        return (len(selected) == 1 and selected[0].get("status") == "completed"
                and selected[0].get("conclusion") == conclusion)

    return ((required != "full" or mode == "full")
            and run.get("path") == ".github/workflows/" + WORKFLOW
            and run.get("event") == "pull_request"
            and run.get("head_sha") == head
            and run.get("status") == "completed"
            and run.get("conclusion") == "success"
            and evidence["run_id"] == run.get("id")
            and evidence["attempt"] == run.get("run_attempt")
            and subject["base"] == base
            and subject["head"] == head
            and subject["tree"] == tree
            and completed(JOBS[mode], "success")
            and completed(other, "skipped")
            and completed(GATE, "success"))


def decode_receipt(data):
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        if archive.namelist() != ["qualification.json"]:
            raise ValueError("unexpected receipt archive")
        if archive.getinfo("qualification.json").file_size > 8192:
            raise ValueError("oversized receipt")
        value = decode_json(archive.read("qualification.json"))
        if not valid_receipt(value):
            raise ValueError("invalid or obsolete qualification receipt")
        return value


def api(repo, endpoint):
    return subprocess.check_output(["gh", "api", f"repos/{repo}/{endpoint}"],
                                   cwd=ROOT, timeout=get('receipts', 'lookup_timeout_seconds'), stderr=subprocess.DEVNULL)


def find_qualified_receipt(repo, head, tree, required, *, base=None, require_bank=False):
    """Shared discovery for merge receipts and stacked parent banks."""
    if not re.fullmatch(r"[0-9a-f]{40}", head):
        return None
    try:
        runs = json.loads(api(repo, f"actions/workflows/{WORKFLOW}/runs?event=pull_request&head_sha={head}&status=success&per_page=10"))["workflow_runs"]
    except ERRORS as exc:
        print(f"Cannot list qualification candidates ({type(exc).__name__}).")
        return None
    for run in runs:
        try:
            if (run.get("head_repository") or {}).get("full_name") != repo:
                continue
            rid, attempt = run["id"], run["run_attempt"]
            items = json.loads(api(repo, f"actions/runs/{rid}/artifacts?per_page=100"))["artifacts"]
            items = [item for item in items if not item["expired"]]
            if require_bank and not any(item["name"] == bank_name(attempt) for item in items):
                continue
            for item in items:
                if item["name"] != RECEIPT_NAME:
                    continue
                try:
                    receipt = decode_receipt(api(repo, f"actions/artifacts/{item['id']}/zip"))
                    jobs = json.loads(api(repo, f"actions/runs/{rid}/attempts/{attempt}/jobs?per_page=100"))["jobs"]
                    if matches(receipt, run, jobs, receipt["subject"]["base"] if base is None else base,
                               head, tree, required):
                        return receipt
                except ERRORS as exc:
                    print(f"Receipt candidate unavailable ({type(exc).__name__}); checking remaining candidates.")
        except ERRORS as exc:
            print(f"Run receipt unavailable ({type(exc).__name__}); checking remaining runs.")
    return None


def find_branch_update_receipt(repo, base, head, tree, required, *, previous=None):
    """Accept a two-parent branch update only for an exact qualified tree."""
    try:
        parts = git("rev-list", "--parents", "-n", "1", head).split()
        if len(parts) != 3 or parts[0] != head or parts[2] != base:
            return None
        original = parts[1]
        if previous is not None and original != previous:
            return None
        if git("rev-parse", head + "^{tree}") != tree:
            return None
        return find_qualified_receipt(repo, original, tree, required, base=base)
    except ERRORS:
        return None


def find_pr_update_receipt(base, commit, required):
    """Check the actual synchronize event and its exact checked-out merge."""
    if os.environ.get("GITHUB_EVENT_NAME") != "pull_request":
        return None
    repo = os.environ.get("GITHUB_REPOSITORY")
    if not repo:
        return None
    try:
        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
        pr = event["pull_request"]
        if (event["action"] != "synchronize" or pr["head"]["repo"]["full_name"] != repo
                or pr["base"]["repo"]["full_name"] != repo
                or pr["base"]["ref"] != "main" or pr["base"]["sha"] != base):
            return None
        previous = event["before"]
        head = pr["head"]["sha"]
        if event["after"] != head or not re.fullmatch(r"[0-9a-f]{40}", previous):
            return None
        parts = git("rev-list", "--parents", "-n", "1", commit).split()
        if len(parts) != 3 or parts[1:] != [base, head]:
            return None
        tree = git("rev-parse", commit + "^{tree}")
        return find_branch_update_receipt(repo, base, head, tree, required,
                                          previous=previous)
    except ERRORS:
        return None


def find_merge_receipt(before, commit, required):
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
    except ERRORS as exc:
        print(f"Merge identity unavailable; full qualification required ({type(exc).__name__}).")
        return None
    receipt = find_qualified_receipt(repo, head, tree, required, base=base)
    if receipt is None:
        receipt = find_branch_update_receipt(repo, base, head, tree, required)
    if receipt is None:
        print("No exact successful current receipt found; full qualification required.")
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=JOBS)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if os.environ.get("GITHUB_EVENT_NAME") != "pull_request":
        raise SystemExit("Receipts are emitted by successful PR proof jobs only")
    receipt = make_receipt(args.mode, os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"])
    if not valid_receipt(receipt):
        raise SystemExit("Cannot emit invalid qualification receipt")
    args.out.write_bytes(json_bytes(receipt))
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
            stream.write(f"artifact_name={RECEIPT_NAME}\n")


if __name__ == "__main__":
    main()
