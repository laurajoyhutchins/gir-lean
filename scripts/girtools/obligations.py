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
    def __init__(self, cache=None, graph=None, out=None, *, fresh=False,
                 directory=None, evidence_from=(), history_limit=1024):
        if cache is not None:
            directory, evidence_from, history_limit = (
                cache.directory, cache.banks, cache.history_limit)
        if directory is None or history_limit < 0:
            raise ValueError("invalid obligation bank")
        from pathlib import Path
        directory = Path(directory).resolve()
        self.directory = directory / "obligations"
        self.banks = tuple(p / "obligations" for p in dict.fromkeys(
            [directory, *(Path(p).resolve() for p in evidence_from)]))
        self.fresh, self.history_limit = fresh, history_limit
        self.pending, self.results, self.objects = {}, {}, {}
        self.keys, self.graph, self.out = {}, {}, None
        if cache is not None:
            self.bind_objects(cache, graph, out)

    def bind_objects(self, cache, graph, out):
        if self.out is not None or cache.directory / "obligations" != self.directory:
            raise ValueError("invalid object binding")
        self.keys, self.graph, self.out = cache.keys, graph, out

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
        return self.run_key(name, self.identity(name, roots), check)

    def run_input(self, name, inputs, check):
        key = digest({"schema": SCHEMA, "name": name, "inputs": inputs})
        return self.run_key(name, key, check)

    def run_key(self, name, key, check):
        if name in self.results:
            raise ValueError("duplicate auxiliary obligation: " + name)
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
