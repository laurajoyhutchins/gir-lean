#!/usr/bin/env python3
"""Dependency and evidence ledger checker. Never promotes a proof automatically."""
import argparse
from collections import Counter
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import re
import subprocess
import sys

from .project import ROOT
DEFAULT = ROOT / "docs/milestones/complexity-completion.md"
STATES = {"ADMITTED", "QUALIFIED", "FOCUSED", "CANDIDATE", "OPEN", "BLOCKED"}
# Baseline acceptance scope cannot be made green by deleting an open row.
LEGACY_REQUIRED = set("F01 F02 C01 C02 C03 B01 P01 P02 P03 P04 P05 P06 P07 P08 P09 P10 R01 R02 L01 U01 U02 D01 D02 U03 A01 A02".split())
REQUIRED = set("F01 F02 U01 R01 P09 U02 L01 D01 D02 A01 U03 A02".split())
LEGACY = DEFAULT.with_name("complexity-completion-legacy.md")
ID = re.compile(r"[A-Z][0-9]{2}")
RECEIPT = re.compile(r"\bfull=([0-9a-f]{40})@([1-9][0-9]*)\b")


@dataclass(frozen=True)
class Row:
    id: str
    boundary: str
    dependencies: tuple[str, ...]
    state: str
    evidence: str


def parse(text):
    rows = {}
    for lineno, line in enumerate(text.splitlines(), 1):
        if not re.match(r"^\|\s*[A-Z][0-9]{2}\b", line):
            continue
        parts = [p.strip() for p in line.strip().strip("|").split("|")]
        if len(parts) != 5:
            raise ValueError(f"line {lineno}: expected five table cells")
        key, boundary, deps, state, evidence = parts
        if not ID.fullmatch(key) or key in rows:
            raise ValueError(f"line {lineno}: invalid or duplicate ID {key}")
        if state not in STATES or not boundary or not evidence:
            raise ValueError(f"{key}: invalid state, boundary or evidence")
        ds = () if deps == "—" else tuple(x.strip() for x in deps.split(","))
        if len(ds) != len(set(ds)) or any(not ID.fullmatch(d) for d in ds):
            raise ValueError(f"{key}: malformed dependencies")
        rows[key] = Row(key, boundary, ds, state, evidence)
    if not rows:
        raise ValueError("no obligation rows found")
    return rows


def validate(rows, required=()):
    missing_ids = set(required) - rows.keys()
    if missing_ids:
        raise ValueError(f"missing required obligation IDs {sorted(missing_ids)}")
    visited, visiting, order = set(), set(), []
    def visit(key):
        if key in visiting:
            raise ValueError(f"dependency cycle at {key}")
        if key in visited:
            return
        if key not in rows:
            raise ValueError(f"unknown dependency {key}")
        visiting.add(key)
        for d in rows[key].dependencies:
            visit(d)
        visiting.remove(key)
        visited.add(key)
        order.append(key)
    for key in rows:
        visit(key)
    for row in rows.values():
        if row.state in {"ADMITTED", "QUALIFIED"} and not RECEIPT.search(row.evidence):
            raise ValueError(f"{row.id}: missing exact full replay receipt")
        if row.state == "ADMITTED":
            missing = [d for d in row.dependencies if rows[d].state != "ADMITTED"]
            if missing:
                raise ValueError(f"{row.id}: admitted with unadmitted dependencies {missing}")
        if row.state == "BLOCKED" and all(rows[d].state == "ADMITTED" for d in row.dependencies):
            raise ValueError(f"{row.id}: stale BLOCKED state; all prerequisites admitted")
    return order


def integration_health(text):
    markers = re.findall(r"<!-- integration: (CLEAR|BLOCKED) -->", text)
    if len(markers) != 1:
        raise ValueError("expected exactly one integration health marker")
    return markers[0]


def report(rows, order, integration="CLEAR"):
    result = {"total": len(rows), "counts": dict(Counter(r.state for r in rows.values())),
              "admission_ready": [], "implementation_ready": [], "blocked": [],
              "integration": integration,
              "done": integration == "CLEAR" and all(r.state == "ADMITTED" for r in rows.values())}
    for key in order:
        r = rows[key]
        if r.state == "ADMITTED":
            continue
        blockers = [d for d in r.dependencies if rows[d].state != "ADMITTED"]
        item = asdict(r)
        item["blockers"] = blockers
        if blockers:
            result["blocked"].append(item)
        elif r.state == "QUALIFIED":
            result["admission_ready"].append(item)
        else:
            result["implementation_ready"].append(item)
    return result


def verify_evidence(rows, repo):
    cache = {}
    for row in rows.values():
        if row.state not in {"ADMITTED", "QUALIFIED"}:
            continue
        for sha, run in RECEIPT.findall(row.evidence):
            if run not in cache:
                raw = subprocess.check_output(
                    ["gh", "api", f"repos/{repo}/actions/runs/{run}"], text=True)
                cache[run] = json.loads(raw)
                jobs = json.loads(subprocess.check_output(
                    ["gh", "api", f"repos/{repo}/actions/runs/{run}/jobs?per_page=100"], text=True))["jobs"]
                if not any(j.get("name") == "kernel" and j.get("conclusion") == "success"
                           for j in jobs):
                    raise ValueError(f"{row.id}: full replay job did not succeed in run {run}")
            r = cache[run]
            if (r.get("head_sha"), r.get("status"), r.get("conclusion"), r.get("name")) != (
                sha, "completed", "success", "GIR kernel qualification"
            ):
                raise ValueError(f"{row.id}: mismatched or unsuccessful full run {run}")
            if row.state == "ADMITTED":
                subprocess.run(["git", "merge-base", "--is-ancestor", sha, "HEAD"],
                               cwd=ROOT, check=True)
    return len(cache)


def render(r):
    lines = [f'# Proof completion: {r["counts"].get("ADMITTED", 0)}/{r["total"]} admitted',
             "", f"Integration health: **{r['integration']}**",
             "", "Counts are obligations, not effort estimates.", "",
             "| State | Count |", "| --- | ---: |"]
    lines += [f"| {s} | {r['counts'].get(s, 0)} |" for s in sorted(STATES)]
    for key, label in [("admission_ready", "Admission candidates"),
                       ("implementation_ready", "Unblocked implementation / qualification"),
                       ("blocked", "Outstanding dependency gates")]:
        lines += ["", f"## {label}", ""]
        for item in r[key]:
            suffix = f" (needs {', '.join(item['blockers'])})" if item["blockers"] else ""
            lines.append(f"- **{item['id']}** [{item['state']}] {item['boundary']}{suffix}")
        if not r[key]:
            lines.append("None.")
    lines += ["", f"Final gate: {'PASS (ledger only)' if r['done'] else 'OPEN'}",
              "Independent mathematical review and exact final-head kernel replay remain mandatory."]
    return "\n".join(lines)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--ledger", type=Path, default=DEFAULT)
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--gate", action="store_true")
    ap.add_argument("--verify-evidence", action="store_true")
    ap.add_argument("--repo", default="laurajoyhutchins/gir-lean")
    args = ap.parse_args(argv)
    try:
        ledger = args.ledger.read_text(encoding="utf-8")
        rows = parse(ledger)
        required = LEGACY_REQUIRED if args.ledger.resolve() == LEGACY.resolve() else REQUIRED
        order = validate(rows, required)
        result = report(rows, order, integration_health(ledger))
        if args.verify_evidence:
            result["verified_full_runs"] = verify_evidence(rows, args.repo)
        print(json.dumps(result, indent=2) if args.json else render(result))
        return 1 if args.gate and not result["done"] else 0
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        print(f"ledger error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
