"""Conservative source-local witness migration. Emit a patch, never edit checkout."""
import argparse
from collections import defaultdict
import difflib
import json
from pathlib import Path
import re
import sys

from lean_verification.resources import lean_command
from lean_verification.source_migration import propose_module, trial
from .inspection import revision_metadata
from .project import Project

NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
MARKER = "GIR_WITNESS_RANGE "
TACTICS = {"numbered_fun", "derive_machine"}


def emit(name, status, detail=""):
    print(json.dumps({"name": name, "status": status, "detail": detail}), file=sys.stderr, flush=True)


def migrate_module(source, names, run, report=emit):
    """Adapt the shared transaction to the witness compiler."""
    def replacement(row):
        if row.get("tactic") not in TACTICS:
            raise ValueError("Unknown witness synthesis tactic")
        return ("by " + row["tactic"]).encode("utf-8")

    return propose_module(
        source, names, run, report,
        locate=lambda n: "#locate_witness_body " + n,
        marker=MARKER,
        replacement=replacement,
        checked=lambda new, old: b"checked_witness% (" + new + b") (" + old + b")",
        prefer=lambda old, new: len(new) < len(old))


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
