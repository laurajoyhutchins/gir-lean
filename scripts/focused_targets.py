"""Select focused Lake targets for any stacked PR, without branch-name tables."""
from pathlib import Path
from mathlib_imports import imports
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
FULL = {"GIR", "GIRTests"}
ROOTS = {"GIR.lean", "GIRTests.lean"}
CI_ONLY = {
    "scripts/test_focused_targets.py",
}
OPTIONAL = "vendor/anthropic/"
CONTRACT = "research/contract/"
IMPORT = re.compile(r"import\s+([A-Za-z0-9_.]+)\s*")
COMMENT = re.compile(r"/-(?![!\-]).*?-/|--[^\n]*", re.S)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def module(path):
    return path.removeprefix(CONTRACT).removesuffix(".lean").replace("/", ".")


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
            old = umbrella(read_old(path).replace("/-!", "/-")) if status == "M" else None
            new = umbrella(read_new(path)) if status == "M" else None
            if old is None or new is None or not old <= new:
                broad = True
            else:
                targets.update(new - old)
        elif path.endswith(".lean") and path.startswith(("GIR/", "GIRTests/", CONTRACT)):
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


def affected_consumers(targets, sources):
    """Return affected semantic modules; traverse import-only aggregators."""
    reverse = {}
    for name, source in sources.items():
        for dep in imports(source):
            reverse.setdefault(dep, set()).add(name)
    seen = set(targets)
    todo = list(targets)
    while todo:
        for consumer in reverse.get(todo.pop(), ()):
            if consumer not in seen:
                seen.add(consumer)
                todo.append(consumer)
    return sorted(set(targets) | {
        name for name in seen - set(targets)
        if umbrella(sources[name].replace("/-!", "/-").replace("/--", "/-")) is None
    })


def main():
    probe_exists = (ROOT / "vendor/anthropic/AnthropicProbe.lean").is_file()
    contract_tests = {"CounterTests"} if (ROOT / CONTRACT / "CounterTests.lean").is_file() else set()
    if len(sys.argv) != 2:
        print("\n".join(sorted(FULL | contract_tests | ({"AnthropicProbe"} if probe_exists else set()))))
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
    sources = {module(p): (ROOT / p).read_text()
               for p in git("ls-files", "-z", "*.lean").split("\0")
               if p and (p in ROOTS or p.startswith(("GIR/", "GIRTests/", CONTRACT)))
               and (ROOT / p).is_file()}
    if set(targets) & (FULL | {"AnthropicProbe"}):
        targets = sorted(set(targets) | contract_tests)
    print("\n".join(affected_consumers(targets, sources)))


if __name__ == "__main__":
    main()
