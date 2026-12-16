"""Select focused Lake targets for any stacked PR, without branch-name tables."""
from pathlib import Path
from .project import ROOT, Project, module_name
from lean_verification.project import inspect_headers
from lean_verification.graph import reachable, reverse_graph
import subprocess
import sys

FULL = {"GIR", "GIRTests"}
ROOTS = {"GIR.lean", "GIRTests.lean"}
CI_ONLY = {
    "scripts/test_focused_targets.py",
}
OPTIONAL = "vendor/anthropic/"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def module(path):
    return module_name(path)


def umbrella(row):
    return set(row["imports"]) if row["umbrella"] else None


def lake_core(source):
    # The optional probe is an isolated library, not a default GIR dependency.
    marker = "/-- Optional reuse experiment; not a default target. -/"
    return source.split(marker, 1)[0].rstrip()


def select(changes, read_old, read_new, probe_exists, deleted_importers):
    targets = set()
    broad = False
    deleted = set()
    for status, path in changes:
        if path.startswith(OPTIONAL):
            if path.endswith(".lean"):
                if probe_exists:
                    targets.add("AnthropicProbe")
                else:
                    broad = True
        elif path == "lakefile.lean":
            if status == "M" and probe_exists and lake_core(read_old(path)) == lake_core(read_new(path)):
                targets.add("AnthropicProbe")
            else:
                broad = True
        elif path in {"lean-toolchain", "lake-manifest.json"}:
            broad = True
        elif path in CI_ONLY:
            continue
        elif path.startswith(("scripts/", ".github/workflows/", ".github/actions/")):
            broad = True
        elif path in ROOTS:
            old = new = None
            if status == "M":
                rows = inspect_headers({"old": read_old(path), "new": read_new(path)}, root=ROOT)
                old, new = umbrella(rows["old"]), umbrella(rows["new"])
                # Reordering existing imports is not an additive-only change.
                if old is not None and new is not None:
                    previous = rows["old"]["imports"]
                    current = rows["new"]["imports"]
                    if (len(set(previous)) != len(previous) or len(set(current)) != len(current)
                            or [n for n in current if n in old] != previous):
                        old = None
            if old is None or new is None or not old <= new:
                broad = True
            else:
                targets.update(new - old)
        elif path.endswith(".lean") and path.startswith(("GIR/", "GIRTests/")):
            if status == "D":
                deleted.add(module(path))
            else:
                targets.add(module(path))
        elif path.startswith("vendor/"):
            broad = True
    # A removed module must not remain imported. Fail closed if any live
    # source still references it; otherwise the other changed modules suffice.
    if deleted:
        remaining = deleted_importers(deleted)
        if remaining:
            raise SystemExit("Deleted module still imported: " + ", ".join(remaining))
    if broad:
        targets.update(FULL)
        if probe_exists:
            targets.add("AnthropicProbe")
    return sorted(targets)


def affected_headers(targets, headers):
    """Traverse semantic consumers using already inspected headers."""
    graph = {name: tuple(row["imports"]) for name, row in headers.items()}
    seen = reachable(reverse_graph(graph), targets, strict=False)
    return sorted(set(targets) | {
        name for name in seen - set(targets)
        if not headers[name]["umbrella"]
    })


def affected_consumers(targets, sources):
    return affected_headers(targets, inspect_headers(sources))


def main():
    probe_exists = (ROOT / "vendor/anthropic/AnthropicProbe.lean").is_file()
    if len(sys.argv) != 2:
        print("\n".join(sorted(FULL | ({"AnthropicProbe"} if probe_exists else set()))))
        return
    base = sys.argv[1]
    # --no-renames makes a move an explicit delete plus add.
    fields = git("diff", "--name-status", "--no-renames", "-z", base, "HEAD").rstrip("\0").split("\0")
    changes = list(zip(fields[::2], fields[1::2])) if fields != [""] else []
    tracked = set(git("ls-files", "-z", "*.lean").split("\0"))
    # A deleted dependency is checked against all remaining tracked Lean headers.
    # Reuse the project catalog for registered files; parse other tracked files
    # in one batch only when a deletion actually requires it.
    project = None
    def catalog():
        nonlocal project
        if project is None:
            project = Project()
        return project

    def importers(deleted):
        p = catalog()
        known = {mod.path.relative_to(ROOT).as_posix(): p.header_details[name]
                 for name, mod in p.modules.items()}
        extra = {path: (ROOT / path).read_text() for path in tracked
                 if path and path not in known and (ROOT / path).is_file()}
        rows = {**known, **inspect_headers(extra, root=ROOT)}
        return sorted(path for path, row in rows.items()
                      if path in tracked and set(row["imports"]) & deleted)

    targets = select(changes, lambda p: git("show", f"{base}:{p}"),
                     lambda p: (ROOT / p).read_text(), probe_exists, importers)
    p = catalog()
    headers = {name: p.header_details[name]
               for name, mod in p.owned("GIR", "GIRTests").items()
               if mod.path.relative_to(ROOT).as_posix() in tracked}
    print("\n".join(affected_headers(targets, headers)))


if __name__ == "__main__":
    main()
