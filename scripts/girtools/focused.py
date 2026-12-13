"""Select focused Lake targets for any stacked PR, without branch-name tables."""
from pathlib import Path
from .project import ROOT, Project, imports, module_name
from .graph import reachable, reverse_graph
from .policy import BOUNDARIES, replacement_metadata_only
import re
import subprocess
import sys

FULL = {"GIR", "GIRTests"}
ROOTS = {"GIR.lean", "GIRTests.lean"}
CI_ONLY = {
    "scripts/test_focused_targets.py",
}
OPTIONAL = "vendor/anthropic/"
IMPORT = re.compile(r"import\s+([A-Za-z0-9_.]+)\s*")
COMMENT = re.compile(r"/-(?![!\-]).*?-/|--[^\n]*", re.S)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def module(path):
    return module_name(path)


def umbrella(source):
    """Only ordinary comment/import roots can be checked import-by-import."""
    names = set()
    for line in COMMENT.sub("", source).splitlines():
        if not line.strip():
            continue
        m = IMPORT.fullmatch(line.strip())
        if not m:
            return None
        names.add(m[1])
    return names


def lake_core(source):
    # The optional probe is an isolated library, not a default GIR dependency.
    marker = "/-- Optional reuse experiment; not a default target. -/"
    return source.split(marker, 1)[0].rstrip()


def select(changes, read_old, read_new, probe_exists, deleted_importers):
    targets = set()
    broad = False
    deleted = set()
    paths = {path for _, path in changes}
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
        elif path == BOUNDARIES and status == "M" and replacement_metadata_only(read_old(path), read_new(path), paths):
            continue
        elif path.startswith("blueprint/src/chapters/") and path.endswith(".tex"):
            targets.add("GIR")
        elif path.startswith(("scripts/", ".github/workflows/", ".github/actions/")):
            broad = True
        elif path in ROOTS:
            old = umbrella(read_old(path).replace("/-!", "/-")) if status == "M" else None
            new = umbrella(read_new(path)) if status == "M" else None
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
    # Pure retirements still need the public and test roots checked.
    if deleted and not targets:
        targets.update(FULL)
    return sorted(targets)


def affected_consumers(targets, sources):
    """Return affected semantic modules; traverse import-only aggregators."""
    graph = {name: tuple(imports(source)) for name, source in sources.items()}
    seen = reachable(reverse_graph(graph), targets, strict=False)
    return sorted(set(targets) | {
        name for name in seen - set(targets)
        if umbrella(sources[name].replace("/-!", "/-").replace("/--", "/-")) is None
    })


def main():
    probe_exists = (ROOT / "vendor/anthropic/AnthropicProbe.lean").is_file()
    if len(sys.argv) != 2:
        print("\n".join(sorted(FULL | ({"AnthropicProbe"} if probe_exists else set()))))
        return
    base = sys.argv[1]
    # --no-renames makes a move an explicit delete plus add.
    fields = git("diff", "--name-status", "--no-renames", "-z", base, "HEAD").rstrip("\0").split("\0")
    changes = list(zip(fields[::2], fields[1::2])) if fields != [""] else []
    def importers(deleted):
        # Conservative text scan also catches public/private/meta imports
        # and uncommon whitespace. False positives fail safely.
        pattern = re.compile(r"\bimport\s+(?:all\s+)?(?:" +
                             "|".join(re.escape(x) for x in sorted(deleted)) +
                             r")(?![A-Za-z0-9_.])")
        return [p for p in git("ls-files", "-z", "*.lean").split("\0")
                if p and (ROOT / p).is_file() and pattern.search((ROOT / p).read_text())]
    targets = select(changes, lambda p: git("show", f"{base}:{p}"),
                     lambda p: (ROOT / p).read_text(), probe_exists, importers)
    tracked = set(git("ls-files", "-z", "*.lean").split("\0"))
    sources = {name: mod.path.read_text()
               for name, mod in Project().owned("GIR", "GIRTests").items()
               if mod.path.relative_to(ROOT).as_posix() in tracked}
    print("\n".join(affected_consumers(targets, sources)))


if __name__ == "__main__":
    main()
