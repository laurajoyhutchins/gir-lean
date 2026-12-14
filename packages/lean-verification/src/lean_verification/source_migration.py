"""Project-independent source-local Lean migration transactions."""
from contextlib import contextmanager
from pathlib import Path
import json
import os
import subprocess
import tempfile


HELPER_MODULE = "LeanVerification.SourceMigration"
HELPER_PREFIX = f"import {HELPER_MODULE}\n".encode("utf-8")
HELPER_MARKER = "LEAN_DECLARATION_RANGE "
HELPER_SOURCE = Path(__file__).resolve().parent / "lean/SourceMigration.lean"


@contextmanager
def source_tools(command, root, timeout=None):
    """Compile the generic helper once into scratch; never register a Lake target."""
    with tempfile.TemporaryDirectory(prefix="lean-source-tools-") as directory:
        base = Path(directory)
        source = base.joinpath(*HELPER_MODULE.split(".")).with_suffix(".lean")
        source.parent.mkdir(parents=True)
        source.write_bytes(HELPER_SOURCE.read_bytes())
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(base), env.get("LEAN_PATH"))))
        result = subprocess.run(
            [*command, "-DwarningAsError=true", "--root=" + str(base),
             "-o", str(source.with_suffix(".olean")), str(source)],
            cwd=root, env=env, capture_output=True, text=True, timeout=timeout)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        yield env


def trial(command, root, module, options, text, timeout, *, env=None):
    """Retain the actual module name but write no .olean or checkout source."""
    with tempfile.TemporaryDirectory(prefix="lean-source-trial-") as directory:
        base = Path(directory)
        target = base.joinpath(*module.split(".")).with_suffix(".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(text)
        try:
            result = subprocess.run(
                [*command, *options, "-DwarningAsError=true", "--root=" + str(base), str(target)],
                cwd=root, env=env, capture_output=True, text=True, timeout=timeout)
            return result.returncode == 0, result.stdout + result.stderr
        except subprocess.TimeoutExpired:
            return False, "source trial exceeded configured timeout"


def locate_rows(output, names, size, marker, *, prefix_size=0):
    rows = {}
    for line in output.splitlines():
        if line.startswith(marker):
            row = json.loads(line[len(marker):])
            name = row["name"]
            if name not in names or name in rows:
                raise ValueError("Unexpected or duplicate declaration range")
            if "error" not in row:
                a, b = row["start"], row["stop"]
                if not (type(a) is int and type(b) is int and prefix_size <= a < b <= prefix_size + size):
                    raise ValueError("Invalid declaration body range")
                row = {**row, "start": a - prefix_size, "stop": b - prefix_size}
            rows[name] = row
    if set(rows) != set(names):
        raise ValueError("Incomplete declaration range report")
    ordered = sorted((r["start"], r["stop"]) for r in rows.values() if "error" not in r)
    if any(b > c for (_, b), (c, _) in zip(ordered, ordered[1:])):
        raise ValueError("Overlapping declaration body ranges")
    return rows


def propose_module(source, names, run, report, *, locate, marker, replacement, checked,
                   prefer=None, instrumented_prefix=b""):
    """Validate cumulative source edits with caller-supplied Lean commands and policy.

    locate(name) emits a command reporting UTF-8 byte ranges; replacement(row)
    returns a proposed term, and checked(new, old) constructs the source-local
    equality trial. Optional prefer(old, new) is an advisory replacement policy;
    it is deliberately independent of the equality gate. The optional import
    prefix is applied only to range/equality trials, never to the clean source.
    Neither the parser nor the equality rule is reimplemented in Python. The original checkout and build artifacts are never modified.
    """
    if b"\r" in source:
        for name in names:
            report(name, "skipped", "source must use LF line endings")
        return source
    appendix = "\n" + "".join(locate(n) + "\n" for n in names)
    ok, log = run(instrumented_prefix + source + appendix.encode("utf-8"))
    if not ok:
        for name in names:
            report(name, "blocked", log[-4000:])
        return source
    rows = locate_rows(log, names, len(source), marker, prefix_size=len(instrumented_prefix))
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
        new = replacement(row)
        new.decode("utf-8")
        if old == new or (prefer is not None and not prefer(old, new)):
            report(name, "skipped", "unchanged or rejected by replacement policy")
            continue
        if b"--" in old or b"/-" in old:
            report(name, "skipped", "preserve comments inside declaration")
            continue
        checked_proposal = checked_current[:a] + checked(new, old) + checked_current[b:]
        ok, log = run(instrumented_prefix + checked_proposal)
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
