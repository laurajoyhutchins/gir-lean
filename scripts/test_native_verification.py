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
from lean_verification.replay_cache import valid_receipt, receipt
from lean_verification.certificates import SCHEMA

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
        cases = [good, {**good, "schema": SCHEMA - 1},
                 {**good, "subject": {**good["subject"], "name": "B"}},
                 {**good, "extra": None}, {**good, "evidence": {"files": {}}},
                 {**good, "evidence": {"files": {"A.olean": "BAD"}}},
                 {**good, "evidence": {"files": {"A.olean": "a"*64, "surplus": "b"*64}}},
                 {**good, "kind": "qualification"}, {**good, "schema": True}, None]
        for meta in cases:
            request = {"operation": "receipt", "expected_schema": SCHEMA,
                       "meta": meta, "key": key,
                       "kind": "module", "name": "A", "required": ["A.olean"],
                       "allowed": ["A.olean", "A.ir"]}
            expected = valid_receipt(meta, key, "module", "A", {"A.olean"}, {"A.olean", "A.ir"})
            self.assertEqual(call(request), expected)


if __name__ == "__main__":
    unittest.main()
