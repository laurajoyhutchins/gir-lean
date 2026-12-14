"""Conservative source-local witness migration. Emit a patch, never edit checkout."""
import argparse
from collections import defaultdict
import difflib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from lean_verification.resources import lean_command
from .inspection import revision_metadata
from .project import Project

NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
MARKER = "GIR_WITNESS_RANGE "
TACTICS = {"numbered_fun", "derive_machine"}


def emit(name, status, detail=""):
    print(json.dumps({"name": name, "status": status, "detail": detail}), file=sys.stderr, flush=True)


def trial(command, root, module, options, text, timeout):
    """Retain the actual module name but write no .olean or checkout source."""
    with tempfile.TemporaryDirectory(prefix="gir-witness-trial-") as directory:
        base = Path(directory)
        target = base.joinpath(*module.split(".")).with_suffix(".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(text)
        try:
            result = subprocess.run(
                [*command, *options, "-DwarningAsError=true", "--root=" + str(base), str(target)],
                cwd=root, capture_output=True, text=True, timeout=timeout)
            return result.returncode == 0, result.stdout + result.stderr
        except subprocess.TimeoutExpired:
            return False, "source trial exceeded configured timeout"


def locate_rows(output, names, size):
    rows = {}
    for line in output.splitlines():
        if line.startswith(MARKER):
            row = json.loads(line[len(MARKER):])
            name = row["name"]
            if name not in names or name in rows:
                raise ValueError("Unexpected or duplicate declaration range")
            if "error" not in row:
                a, b = row["start"], row["stop"]
                if not (isinstance(a, int) and isinstance(b, int) and 0 <= a < b <= size
                        and row["tactic"] in TACTICS):
                    raise ValueError("Invalid declaration body range")
            rows[name] = row
    if set(rows) != set(names):
        raise ValueError("Incomplete declaration range report")
    ordered = sorted((r["start"], r["stop"]) for r in rows.values() if "error" not in r)
    if any(b > c for (_, b), (c, _) in zip(ordered, ordered[1:])):
        raise ValueError("Overlapping declaration body ranges")
    return rows


def migrate_module(source, names, run, report=emit):
    """Propose shorter, equal bodies; validate cumulative edits in source order."""
    if b"\r" in source:
        for name in names:
            report(name, "skipped", "source must use LF line endings")
        return source
    appendix = "\n" + "".join(f"#locate_witness_body {n}\n" for n in names)
    ok, log = run(source + appendix.encode("utf-8"))
    if not ok:
        for name in names:
            report(name, "blocked", log[-4000:])
        return source
    rows = locate_rows(log, names, len(source))
    for name, row in rows.items():
        if "error" in row:
            report(name, "skipped", row["error"])
    current = source
    checked_current = source
    # Descending offsets keep earlier unedited ranges valid.
    for row in sorted((r for r in rows.values() if "error" not in r),
                      key=lambda r: r["start"], reverse=True):
        a, b, name = row["start"], row["stop"], row["name"]
        old = current[a:b]
        old.decode("utf-8")  # reject non-codepoint byte ranges
        new = ("by " + row["tactic"]).encode()
        if old == new or len(new) >= len(old):
            report(name, "skipped", "already synthesized or no reduction in RHS bytes")
            continue
        if b"--" in old or b"/-" in old:
            report(name, "skipped", "preserve comments inside declaration")
            continue
        checked = b"checked_witness% (" + new + b") (" + old + b")"
        checked_proposal = checked_current[:a] + checked + checked_current[b:]
        ok, log = run(checked_proposal)
        if not ok:
            report(name, "rejected", log[-4000:])
            continue
        proposed = current[:a] + new + current[b:]
        ok, log = run(proposed)
        if not ok:
            report(name, "rejected", log[-4000:])
            continue
        current = proposed
        checked_current = checked_proposal
        report(name, "proposed", "source-local kernel equality and clean module re-elaboration")
    return current


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audit", type=Path, nargs="+", help="JSONL witness audit page(s)")
    parser.add_argument("--timeout", type=float, help="wall seconds per temporary Lean invocation")
    args = parser.parse_args(argv)
    if args.timeout is not None and args.timeout <= 0:
        parser.error("timeout must be positive")
    revision = revision_metadata()
    if revision["dirty"]:
        parser.error("migration requires a clean checkout; save audit pages outside the checkout")
    project = Project()
    modules = project.qualification_modules()
    grouped = defaultdict(set)
    for page in args.audit:
        with page.open(encoding="utf-8") as stream:
            header = json.loads(next(stream))
            if (header.get("inventory") != "witness synthesis candidates"
                    or header.get("revision") != revision["revision"] or header.get("dirty") is not False):
                parser.error(f"stale or incompatible audit page: {page}")
            for line in stream:
                row = json.loads(line)
                if row.get("status") != "equivalent":
                    continue
                name, module = row["name"], row["module"]
                if not (isinstance(name, str) and NAME.fullmatch(name)
                        and isinstance(module, str) and NAME.fullmatch(module)
                        and module in modules and modules[module].owner == "GIR"):
                    parser.error(f"invalid or non-GIR candidate: {row}")
                grouped[module].add(name)
    command = lean_command(lake_env=True)
    changes = []
    for module, names in sorted(grouped.items()):
        mod = modules[module]
        original = mod.path.read_bytes()
        updated = migrate_module(original, sorted(names),
                                 lambda data: trial(command, project.root, module, mod.options, data, args.timeout))
        if updated != original:
            if mod.path.read_bytes() != original:
                raise RuntimeError("Source changed during migration")
            relative = mod.path.relative_to(project.root).as_posix()
            changes.extend(difflib.unified_diff(original.decode().splitlines(keepends=True),
                                                updated.decode().splitlines(keepends=True),
                                                fromfile="a/" + relative, tofile="b/" + relative))
    if revision_metadata() != revision:
        raise RuntimeError("Checkout changed during migration; discard proposals")
    sys.stdout.write("".join(changes))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
