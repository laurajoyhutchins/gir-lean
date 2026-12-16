"""Incremental preparation of pinned external Lean prerequisites.

The coverage receipt travels with the package cache. It binds a successful
Lake preparation to the exact artifact inventory, pinned inputs and toolchain.
Stat identities are only a local hash memo, not a portable trust assertion.
"""
import json
import os
from pathlib import Path
import platform
import re
import stat
import subprocess

from .build import observe_dependencies, validate_dependency
from .resources import lake_command
from .replay_cache import digest, file_hash, atomic_json, encode_record, decode_record, native_executable, native_call
from .certificates import decode_json
RECEIPT = ".lean-verification-preparation.json"


def requested_roots(modules):
    return sorted({dep for mod in modules.values() for dep in mod.imports
                   if dep not in modules
                   and dep.split(".")[0] not in {"Init", "Lean", "Std", "Lake"}})


def stamp(info):
    return [info.st_dev, info.st_ino, info.st_mode, info.st_size,
            info.st_mtime_ns, info.st_ctime_ns]


def artifact_inventory(packages, names, memo=None, *, rehash=False):
    """Inventory the complete generated package build trees, not only root oleans."""
    memo = memo or {}
    records = {}
    pending = {}
    native = native_executable()
    for name in sorted(names):
        package = packages / name
        base = package / ".lake/build"
        if not base.exists():
            continue
        if base.resolve() != base or not base.is_dir():
            raise ValueError("redirected package build directory: " + name)
        for directory, children, files in os.walk(base, followlinks=False):
            for child in children:
                if (Path(directory) / child).is_symlink():
                    raise ValueError("symlink in package build tree")
            for filename in sorted(files):
                path = Path(directory) / filename
                key = path.relative_to(packages).as_posix()
                before = path.lstat()
                if not stat.S_ISREG(before.st_mode):
                    raise ValueError("nonregular package artifact: " + key)
                identity = stamp(before)
                old = memo.get(key, {})
                if (not rehash and old.get("stamp") == identity
                        and isinstance(old.get("sha256"), str)
                        and re.fullmatch(r"[0-9a-f]{64}", old["sha256"])):
                    checksum = old["sha256"]
                else:
                    if native is not None:
                        pending[key] = identity
                        continue
                    checksum = file_hash(path)
                if stamp(path.lstat()) != identity:
                    raise RuntimeError("package artifact changed during inventory: " + key)
                records[key] = {"stamp": identity, "sha256": checksum}
    if pending:
        hashes = native_call(native, dict(operation="hashes", root=str(packages), paths=sorted(pending)))
        if set(hashes) != set(pending):
            raise RuntimeError("external artifact digest coverage mismatch")
        for key, identity in pending.items():
            if stamp((packages / key).lstat()) != identity:
                raise RuntimeError("package artifact changed during inventory: " + key)
            records[key] = {"stamp": identity, "sha256": hashes[key]}
    return records


def contents(records):
    return {key: value["sha256"] for key, value in records.items()}


def covers(records, roots):
    # Index once rather than traversing the full package inventory for every root.
    from collections import Counter
    modules = Counter(key.split("/.lake/build/lib/lean/", 1)[1]
                      for key in records if "/.lake/build/lib/lean/" in key
                      and key.endswith(".olean"))
    return all(modules[root.replace(".", "/") + ".olean"] == 1 for root in roots)


def environment_identity(data, search_order):
    """Bind the loadable environment, not mutable Lake trace metadata."""
    # Conservative fallback includes unknown/native outputs, not only oleans.
    loadable = {key: value["sha256"] for key, value in data["artifacts"].items()
                if not key.endswith((".trace", ".hash", ".ilean"))}
    return digest({"context": data["context"], "search_order": search_order,
                   "loadable": loadable})


def context(root, observations):
    # Only preparation inputs: do not invalidate for ordinary proof edits.
    configs = [name for name in ("lakefile.lean", "lakefile.toml") if (root / name).is_file()]
    if len(configs) != 1:
        raise ValueError("expected exactly one Lake configuration")
    inputs = {name: file_hash(root / name) for name in
              ("lean-toolchain", "lake-manifest.json", *configs)}
    lock = root / "lean-release-lock.toml"
    if lock.is_file():
        inputs[lock.name] = file_hash(lock)
    engine = Path(__file__).resolve().parent
    inputs.update({"verifier:" + name: file_hash(engine / name) for name in
                   ("external.py", "build.py", "replay_cache.py", "certificates.py")})
    native = native_executable()
    if native is not None:
        inputs["native_executable"] = file_hash(native)
    versions = {name: subprocess.check_output([name, "--version"], cwd=root, text=True)
                for name in ("lean", "lake")}
    return digest({"files": inputs, "packages": observations, "versions": versions,
                   "platform": [platform.system(), platform.machine()],
                   "environment": {k: v for k, v in os.environ.items()
                       if k.startswith(("LEAN_", "ELAN_", "LAKE_"))
                       and k not in {"LEAN_PATH", "LEAN_SRC_PATH"}}})


def read_receipt(path):
    native = native_executable()
    if native is not None:
        return native_call(native, dict(operation="read-preparation", path=str(path.absolute())))
    try:
        if path.is_symlink():
            return None
        record = decode_json(path.read_bytes())
        if not isinstance(record, dict) or not isinstance(record.get("evidence"), dict):
            return None
        payload = record["evidence"].get("data")
        if not isinstance(payload, dict):
            return None
        identity = digest(["external-preparation", payload.get("context")])
        data = decode_record(record, identity, "preparation", "external")
        if (not isinstance(data, dict)
                or not isinstance(data.get("context"), str)
                or not isinstance(data.get("roots"), list)
                or not all(isinstance(r, str) for r in data["roots"])
                or not isinstance(data.get("artifacts"), dict)):
            return None
        for key, record in data["artifacts"].items():
            if (not isinstance(key, str) or not isinstance(record, dict)
                    or not isinstance(record.get("stamp"), list)
                    or not isinstance(record.get("sha256"), str)
                    or not re.fullmatch(r"[0-9a-f]{64}", record["sha256"])):
                return None
        return data
    except (OSError, ValueError, TypeError):
        return None


def write_receipt(path, data):
    native = native_executable()
    if native is not None:
        native_call(native, dict(operation="write-preparation", path=str(path.absolute()), data=data))
        return
    key = digest(["external-preparation", data["context"]])
    atomic_json(path, encode_record(key, "preparation", "external", data))


class Preparation:
    def __init__(self, root, roots, *, fresh=False):
        self.root = Path(root).resolve()
        self.packages = self.root / ".lake/packages"
        self.path = self.packages / RECEIPT
        self.roots = sorted(set(roots))
        if any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", r)
               for r in self.roots):
            raise ValueError("unsupported external module name")
        self.fresh = fresh
        self.data = None
        self.result = None

    def observe(self):
        observations = observe_dependencies(self.root)
        for name, state in observations.items():
            validate_dependency(name, state)
        return observations

    def build(self, roots):
        if roots:
            native = native_executable()
            if native is not None:
                native_call(native, dict(operation="prepare-external", root=str(self.root), roots=list(roots)))
                return
            subprocess.run(lake_command("--rehash", "build",
                            *["+" + root + ":olean" for root in roots]),
                           cwd=self.root, check=True)

    def run(self, *, build_all=None):
        """Prepare roots, optionally alongside a mandatory fresh package build.

        The caller's combined builder must explicitly request every supplied
        root with the same olean facet as build(). It runs inside the same
        before/after dependency checks and inventory as ordinary preparation.
        No previously published preparation evidence is accepted in this mode.
        """
        if build_all is not None and not self.fresh:
            raise ValueError("combined package build requires fresh preparation")
        before = self.observe()
        identity = context(self.root, before)
        prior = None if self.fresh else read_receipt(self.path)
        if prior is not None and prior["context"] != identity:
            prior = None
        # No pre-build hash walk when there is no reusable receipt. The
        # post-build inventory is the relevant evidence in that case.
        current = (artifact_inventory(self.packages, before, prior["artifacts"])
                   if prior is not None else {})
        valid = (prior is not None and contents(current) == contents(prior["artifacts"])
                 and covers(current, prior["roots"]))
        covered = set(prior["roots"]) if valid else set()
        missing = sorted(set(self.roots) - covered)
        if build_all is not None:
            build_all(missing)
        elif missing:
            self.build(missing)
        if valid and not missing:
            # A second complete inventory is unnecessary on the warm path.
            # The caller verifies this same state again before publication.
            final = current
        else:
            after = self.observe()
            if after != before or context(self.root, after) != identity:
                raise RuntimeError("external preparation inputs changed")
            final = artifact_inventory(self.packages, after, current, rehash=self.fresh)
        self.observations = before
        coverage = sorted(covered | set(self.roots))
        if not covers(final, coverage):
            raise RuntimeError("Lake did not prepare the requested external roots")
        self.data = {"context": identity,
                     "roots": coverage, "artifacts": final,
                     "headers": prior.get("headers", {}) if prior else {}}
        self.result = {"mode": "fresh" if self.fresh or not valid else
                       ("extended" if missing else "reused"),
                       "requested_roots": len(self.roots),
                       "built_roots": len(missing),
                       "covered_roots": len(coverage)}
        print("External preparation: " + json.dumps(self.result, sort_keys=True), flush=True)
        return self.result

    def validate_current(self):
        if self.data is None:
            raise ValueError("external preparation has not run")
        observations = self.observe()
        if context(self.root, observations) != self.data["context"]:
            raise RuntimeError("external preparation context changed")
        current = artifact_inventory(self.packages, observations, self.data["artifacts"])
        if contents(current) != contents(self.data["artifacts"]):
            raise RuntimeError("external artifacts changed during qualification")
        self.data["artifacts"] = current

    def publish(self):
        self.validate_current()
        write_receipt(self.path, self.data)


def qualified_environment(root):
    """Validate a previously published private preparation without building.

    Return its portable identity, excluding file-stat memoization metadata.
    Used by the live status reader; never silently refresh missing evidence.
    """
    path = Path(root).resolve() / ".lake/packages" / RECEIPT
    data = read_receipt(path)
    if data is None:
        raise ValueError("missing or malformed external preparation receipt")
    preparation = Preparation(root, data["roots"])
    preparation.data = data
    preparation.validate_current()
    return digest({"context": data["context"], "roots": data["roots"],
                   "artifacts": contents(data["artifacts"])})
