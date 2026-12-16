"""Exact-source provenance checks for vendored proof support."""
import hashlib
import json
import os
import re
from pathlib import Path
from .project import ROOT, module_name, imports as parse_imports
from lean_verification.graph import reachable, topological_order


def main(root=ROOT):
    vendor = root / "vendor"
    manifest = json.loads((vendor / "SOURCES.json").read_text())
    spec = manifest["upstream"]
    original = spec["modules"]
    pruned = manifest.get("prunedModules", {})
    all_patches = manifest.get("localPatches", {})
    extractions = manifest.get("localExtractions", {})
    retired_extractions = manifest.get("retiredExtractions", {})
    if not (set(pruned) | set(all_patches) | set(extractions) | set(retired_extractions)) <= set(original):
        raise SystemExit("Vendor provenance references an unknown upstream source")
    if set(extractions) & (set(all_patches) | set(pruned)):
        raise SystemExit("An extracted source cannot also be patched or pruned")
    if not set(retired_extractions) <= set(pruned) or set(retired_extractions) & (set(extractions) | set(all_patches)):
        raise SystemExit("Retired extraction must name a pruned source only")
    for path, record in pruned.items():
        retired = retired_extractions.get(path)
        if retired is not None and (retired["originalBlob"] != original[path] or
                not re.fullmatch(r"[0-9a-f]{40}", retired["retiredFromCommit"])):
            raise SystemExit(f"Retired extraction provenance mismatch: {path}")
        last = retired["extractedBlob"] if retired else all_patches.get(path, {}).get("patchedBlob", original[path])
        if (record["originalBlob"] != original[path] or record["lastActiveBlob"] != last):
            raise SystemExit(f"Pruned vendor provenance mismatch: {path}")
    expected = {path: sha for path, sha in original.items() if path not in pruned}
    patches = {path: patch for path, patch in all_patches.items() if path in expected}
    actual = {p.relative_to(root).as_posix() for p in (vendor / "OAI").rglob("*.lean")}
    if actual != set(expected):
        raise SystemExit(f"Vendor inventory mismatch: {actual ^ set(expected)}")

    def blob(data):
        return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

    def module(path):
        return module_name(Path(path).relative_to("vendor"))

    deps = {}
    for path, sha in expected.items():
        data = (root / path).read_bytes()
        if path in extractions:
            record = extractions[path]
            archive = root / record["archive"]
            if (archive.parent != vendor / "provenance" or
                    archive.name != Path(path).name + ".txt"):
                raise SystemExit(f"Invalid extraction archive path: {path}")
            source = archive.read_bytes()
            if blob(source) != sha or record["originalBlob"] != sha:
                raise SystemExit(f"Extraction original byte mismatch: {path}")
            lines = source.splitlines(keepends=True)
            retained = []
            previous = 0
            for start, end in record["retainedLineRanges"]:
                if not previous < start <= end <= len(lines):
                    raise SystemExit(f"Invalid retained line range: {path}")
                retained.extend(lines[start - 1:end])
                previous = end
            additional = record["additionalImports"]
            if any(not re.fullmatch(r"Mathlib\.[A-Za-z0-9_.]+", name)
                   and name not in {module(p) for p in expected} for name in additional):
                raise SystemExit(f"Invalid additional extraction import: {path}")
            header = "".join(f"import {name}\n" for name in additional).encode()
            if data != header + b"".join(retained) or blob(data) != record["extractedBlob"]:
                raise SystemExit(f"Extracted vendor byte mismatch: {path}")
        elif path in patches and patches[path]["kind"] == "lean-4.36-induction-alternative":
            patch = patches[path]
            before, after = b"  | h j ih =>\n", b"  | ind j ih =>\n"
            if (path != "vendor/OAI/Algorithms/SubexponentialSAT/SqrtLogSpace/DisjointReuse/SparseCharging.lean"
                    or patch["originalBlob"] != sha or blob(data) != patch["patchedBlob"]
                    or data.count(after) != 1 or blob(data.replace(after, before, 1)) != sha):
                raise SystemExit(f"Invalid recorded induction-alternative compatibility patch: {path}")
        elif path in patches:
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
        imports = list(parse_imports(data.decode()))
        if "Mathlib" in imports:
            raise SystemExit(f"Root Mathlib import: {path}")
        if any(x.split(".")[0] not in {"OAI", "Mathlib", "Lean", "Std", "Init", "Batteries", "Aesop", "Qq"} for x in imports):
            raise SystemExit(f"Unexpected import family: {path}")
        deps[module(path)] = {x for x in imports if x.startswith("OAI.")}

    roots = {module(p.replace("lean/", "vendor/", 1)) for p in spec["roots"]}
    topological_order(deps)
    seen = reachable(deps, roots)
    if seen != set(deps):
        raise SystemExit(f"Unneeded vendor sources: {set(deps) - seen}")
    declared = set(parse_imports((vendor / "OAI.lean").read_text()))
    if declared != seen:
        raise SystemExit("Vendor import root differs from manifest")
    # Check every direct local consumer, not just the historical vendor roots.
    for directory, children, files in os.walk(root):
        children[:] = [name for name in children
                       if name not in {".git", ".lake", ".venv", "__pycache__"}
                       and Path(directory, name) != vendor]
        for name in files:
            if not name.endswith(".lean"):
                continue
            path = Path(directory, name)
            for dep in parse_imports(path.read_text()):
                if dep.startswith("OAI.") and dep not in seen:
                    raise SystemExit(f"Missing vendor dependency: {path} -> {dep}")
    print(f"Verified {len(expected)} active vendor modules ({len(patches)} recorded patches, {len(extractions)} exact source extractions), {len(pruned)} pruned modules, and exact import closure")
