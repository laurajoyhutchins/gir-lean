"""Trusted auxiliary receipts for exact qualified object closures."""
import json
import os
import re
import sys
import tempfile

from .graph import reachable
from .replay_cache import artifact_files, digest, file_hash

SCHEMA = 1


class Obligations:
    def __init__(self, cache, graph, out, *, fresh=False):
        self.directory = cache.directory / "obligations"
        self.banks = tuple(bank / "obligations" for bank in cache.banks)
        self.keys, self.graph, self.out = cache.keys, graph, out
        self.fresh = fresh
        self.history_limit = cache.history_limit
        self.pending, self.results, self.objects = {}, {}, {}

    def object_identity(self, module):
        if module not in self.objects:
            files = artifact_files(self.out, module)
            if not files or not files[0].name.endswith(".olean"):
                raise ValueError("missing qualified object for obligation: " + module)
            self.objects[module] = {p.name: file_hash(p) for p in files}
        return self.objects[module]

    def identity(self, name, roots):
        roots = list(roots)
        closure = sorted(reachable(self.graph, roots))
        return digest({"schema": SCHEMA, "name": name, "roots": roots,
                       "python": sys.version,
                       "objects": {m: [self.keys[m], self.object_identity(m)]
                                   for m in closure}})

    def read(self, bank, key, name):
        path = bank / (key + ".json")
        try:
            if bank.is_symlink() or path.is_symlink() or not path.is_file():
                return None
            receipt = json.loads(path.read_text())
            if (not isinstance(receipt, dict)
                    or set(receipt) != {"schema", "key", "name", "output", "output_hash"}
                    or type(receipt["schema"]) is not int or receipt["schema"] != SCHEMA
                    or receipt["key"] != key or receipt["name"] != name
                    or not isinstance(receipt["output"], str)
                    or digest(receipt["output"]) != receipt["output_hash"]):
                return None
            return receipt
        except (OSError, ValueError, KeyError, TypeError):
            return None

    def run(self, name, roots, check):
        if name in self.results:
            raise ValueError("duplicate auxiliary obligation: " + name)
        key = self.identity(name, roots)
        receipt = None
        if not self.fresh:
            for bank in self.banks:
                receipt = self.read(bank, key, name)
                if receipt is not None:
                    break
        if receipt is None:
            print("Checking obligation: " + name, flush=True)
            output = check()
            if not isinstance(output, str):
                raise ValueError("expected captured output: " + name)
            receipt = {"schema": SCHEMA, "key": key, "name": name,
                       "output": output, "output_hash": digest(output)}
            self.results[name] = "fresh"
        else:
            print("Reusing obligation: " + name, flush=True)
            self.results[name] = "reused"
        self.pending[key] = receipt
        return receipt["output"]

    def publish(self):
        # Caller must first establish success of all mandatory checks.
        if self.directory.is_symlink():
            raise ValueError("symlink auxiliary bank")
        self.directory.mkdir(parents=True, exist_ok=True)
        for key, receipt in self.pending.items():
            target = self.directory / (key + ".json")
            with tempfile.NamedTemporaryFile(dir=self.directory, prefix=".stage-",
                                             mode="w", encoding="utf-8", delete=False) as stream:
                stage = type(target)(stream.name)
                json.dump(receipt, stream, sort_keys=True)
                stream.write("\n")
                stream.flush()
                os.fsync(stream.fileno())
            try:
                stage.replace(target)
            finally:
                stage.unlink(missing_ok=True)
        old = [p for p in self.directory.iterdir()
               if re.fullmatch(r"[0-9a-f]{64}\.json", p.name)
               and p.stem not in self.pending and p.is_file()]
        old.sort(key=lambda p: (p.stat().st_mtime_ns, p.name), reverse=True)
        for path in old[self.history_limit:]:
            path.unlink()
