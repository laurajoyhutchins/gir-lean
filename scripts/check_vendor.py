"""Check the local proof-support closure and exact source hashes, offline."""
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
vendor = root / "vendor"
manifest = json.loads((vendor / "SOURCES.json").read_text())
spec = manifest["upstream"]
expected = spec["modules"]
patches = manifest.get("localPatches", {})
if not set(patches) <= set(expected):
    raise SystemExit("Patch references an unknown vendor source")
actual = {p.relative_to(root).as_posix() for p in (vendor / "OAI").rglob("*.lean")}
if actual != set(expected):
    raise SystemExit(f"Vendor inventory mismatch: {actual ^ set(expected)}")

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def module(path):
    return path.removeprefix("vendor/").removesuffix(".lean").replace("/", ".")

deps = {}
for path, sha in expected.items():
    data = (root / path).read_bytes()
    if path in patches:
        patch = patches[path]
        before = patch["originalHeader"].encode()
        after = patch["replacementHeader"].encode()
        if (patch["kind"] != "import-header" or patch["originalBlob"] != sha
                or blob(data) != patch["patchedBlob"] or not data.startswith(after)
                or not re.fullmatch(rb"(?:import [A-Za-z0-9_.]+\n)+", before)
                or not re.fullmatch(rb"(?:import [A-Za-z0-9_.]+\n)+", after)
                or blob(before + data[len(after):]) != sha):
            raise SystemExit(f"Invalid recorded import-only vendor patch: {path}")
    elif blob(data) != sha:
        raise SystemExit(f"Vendor byte mismatch: {path}")
    imports = re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", data.decode(), re.M)
    if "Mathlib" in imports:
        raise SystemExit(f"Root Mathlib import: {path}")
    if any(x.split(".")[0] not in {"OAI", "Mathlib", "Lean", "Std", "Init", "Batteries", "Aesop", "Qq"} for x in imports):
        raise SystemExit(f"Unexpected import family: {path}")
    deps[module(path)] = {x for x in imports if x.startswith("OAI.")}

roots = {module(p.replace("lean/", "vendor/", 1)) for p in spec["roots"]}
seen = set()
def visit(m):
    if m in seen:
        return
    if m not in deps:
        raise SystemExit(f"Missing vendor import: {m}")
    seen.add(m)
    for d in deps[m]:
        visit(d)
for m in roots:
    visit(m)
if seen != set(deps):
    raise SystemExit(f"Unneeded vendor sources: {set(deps) - seen}")
declared = set(re.findall(r"^import\s+([A-Za-z0-9_.]+)", (vendor / "OAI.lean").read_text(), re.M))
if declared != seen:
    raise SystemExit("Vendor import root differs from manifest")
print(f"Verified {len(expected)} pinned vendor blobs ({len(patches)} recorded import-only patches) and exact import closure")
