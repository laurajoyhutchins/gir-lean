"""Differential checks of the native Lake-built core against the current host."""
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import unittest

PACKAGE = Path(__file__).resolve().parents[1] / "packages/lean-verification"
sys.path.insert(0, str(PACKAGE / "src"))
from lean_verification.graph import topological_order
from lean_verification.replay_cache import valid_receipt, receipt, EvidenceBank
from tempfile import TemporaryDirectory
from unittest.mock import patch
import hashlib

BIN = Path(os.environ.get("LEAN_VERIFICATION_NATIVE",
                          str(PACKAGE / ".lake/build/bin/lean-verification-plan")))


def call(request, ok=True):
    result = subprocess.run([str(BIN)], input=json.dumps(request) + "\n",
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if ok:
        if result.returncode:
            raise AssertionError(result.stdout + result.stderr)
        return json.loads(result.stdout)
    if not result.returncode:
        raise AssertionError("native verifier accepted malformed input")


def trace(graph):
    return [{"key": n, "deps": deps} for n, deps in graph.items()]


class NativeCore(unittest.TestCase):
    def test_native_evidence_roundtrip(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            bank = root / "bank"
            key = "a"*64
            source = root / "binary payload"
            content = bytes(range(256))*400
            source.write_bytes(content)
            h = hashlib.sha256(content).hexdigest()
            self.assertEqual(call({"operation": "hash", "path": str(source)}), h)
            request = dict(bank=str(bank), key=key, kind="module", name="A",
                           required=["A.olean"], allowed=["A.olean", "A.ir"])
            def native(operation, **extra):
                return call(dict(request, operation=operation, **extra))
            self.assertIsNone(native("lookup"))
            files = native("publish", payloads={"A.olean": str(source)})
            self.assertEqual(files, {"A.olean": h})
            with patch.dict(os.environ, {"LEAN_VERIFICATION_NATIVE": ""}):
                reference = EvidenceBank(bank)
                self.assertEqual(reference.lookup(key, "module", "A", {"A.olean"},
                                                  {"A.olean", "A.ir"}), (bank, files))
                reference.publish("b"*64, "module", "B", {"B.olean": content})
            self.assertEqual(call(dict(request, operation="lookup", key="b"*64,
                                      name="B", required=["B.olean"], allowed=["B.olean"])),
                             {"B.olean": h})
            dest = root / "restore"
            self.assertTrue(native("restore", files=files, destination=str(dest)))
            self.assertEqual((dest / "A.olean").read_bytes(), content)
            # Failed publication leaves the previous qualified entry intact.
            call(dict(request, operation="publish",
                      payloads={"A.olean": str(root / "missing")}), ok=False)
            self.assertEqual(native("lookup"), files)
            entry = bank / key
            (entry / "extra").write_text("unexpected")
            self.assertIsNone(native("lookup"))
            (entry / "extra").unlink()
            (entry / "A.olean").write_bytes(b"corrupt")
            self.assertIsNone(native("lookup"))
            call(dict(request, operation="restore", files=files,
                      destination=str(root / "bad-restore")), ok=False)
            (entry / "A.olean").unlink()
            (entry / "A.olean").symlink_to(source)
            self.assertIsNone(native("lookup"))
            native("publish", payloads={"A.olean": str(source)})
            self.assertEqual(native("lookup"), files)
            blocked = root / "blocked"
            blocked.mkdir()
            (blocked / "A.olean").symlink_to(root / "not-created")
            call(dict(request, operation="restore", files=files,
                      destination=str(blocked)), ok=False)
            self.assertFalse((root / "not-created").exists())
            self.assertEqual(list(bank.glob(".stage-*")), [])

    def test_existing_plan_and_composition(self):
        req = {"required": ["A", "B", "C"], "receipts": ["B"],
               "trace": trace({"A": [], "B": ["A"], "C": ["B"]})}
        self.assertEqual(call(req), ["A", "C"])
        req["trace"][1]["deps"] = ["C"]
        call(req, ok=False)
        req["trace"] = trace({"A": [], "C": [], "B": []})
        call(req, ok=False)

    def test_graph_and_invalidation_differential(self):
        rng = random.Random(20261214)
        for size in (1, 3, 8, 20, 50):
            names = [str(i) for i in range(size)]
            graph = {n: [d for d in names[:i] if rng.randrange(4) == 0]
                     for i, n in enumerate(names)}
            items = list(graph.items())
            rng.shuffle(items)
            graph = dict(items)
            order = call({"operation": "topological", "trace": trace(graph)})
            self.assertEqual(set(order), set(graph))
            self.assertEqual(len(order), len(graph))
            seen = set()
            for n in order:
                self.assertTrue(set(graph[n]) <= seen)
                seen.add(n)
            for changed in (names[:1], names[::3], []):
                dirty = set(changed)
                for n in topological_order(graph):
                    if dirty.intersection(graph[n]):
                        dirty.add(n)
                native = call({"operation": "invalidate", "trace": trace(graph), "changed": changed})
                self.assertEqual(set(native), dirty)
        for graph in ({"A": ["B"]}, {"A": ["B"], "B": ["A"]}, {"A": ["A"]}):
            call({"operation": "topological", "trace": trace(graph)}, ok=False)
        call({"operation": "topological", "trace": [{"key": "A", "deps": []}]*2}, ok=False)
        call({"operation": "invalidate", "trace": trace({"A": []}), "changed": ["B"]}, ok=False)

    def test_receipt_metadata_differential(self):
        key = "0"*64
        good = receipt(key, "module", "A", {"A.olean": "a"*64})
        cases = [good, {**good, "schema": 2}, {**good, "name": "B"},
                 {**good, "extra": None}, {**good, "files": {}},
                 {**good, "files": {"A.olean": "BAD"}},
                 {**good, "files": {"A.olean": "a"*64, "surplus": "b"*64}},
                 {**good, "schema": True}, None]
        for meta in cases:
            request = {"operation": "receipt", "meta": meta, "key": key,
                       "kind": "module", "name": "A", "required": ["A.olean"],
                       "allowed": ["A.olean", "A.ir"]}
            expected = valid_receipt(meta, key, "module", "A", {"A.olean"}, {"A.olean", "A.ir"})
            self.assertEqual(call(request), expected)


if __name__ == "__main__":
    unittest.main()
