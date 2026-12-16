"""Auxiliary evidence regression tests without a Lean build."""
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
import girtools  # register the in-repository engine

from lean_verification.replay_cache import Obligations, QualificationTrace, digest


class ObligationTests(unittest.TestCase):
    def test_trace_rejects_missing_and_duplicate_prerequisites(self):
        trace = QualificationTrace()
        a, b = digest("a"), digest("b")
        with self.assertRaises(ValueError):
            trace.add(b, [a])
        trace.add(a)
        trace.add(b, [a], reused=True)
        self.assertEqual(trace.steps[b], [a])
        self.assertEqual(trace.reused, {b})
        with self.assertRaises(ValueError):
            trace.add(a)

    def test_checked_certificate_graph(self):
        from unittest.mock import patch
        trace = QualificationTrace()
        a, b = digest("a"), digest("b")
        trace.add(a, kind="module", name="A", reused=True)
        trace.add(b, [a], name="prepared-complexity")
        with self.assertRaises(ValueError):
            trace.certificate_graph("rev", [b])
        with patch("lean_verification.lean_helper.helper_command") as helper, \
                patch("lean_verification.replay_cache.subprocess.run") as run:
            helper.return_value.__enter__.return_value = (["lean", "--run", "planner"], {})
            import json
            run.return_value.returncode = 0
            run.return_value.stdout = json.dumps([b])
            trace.certify("planner")
        graph = trace.certificate_graph("rev", [b])
        self.assertEqual(graph["kind"], "qualification-graph")
        self.assertEqual(graph["evidence"]["nodes"][1]["prerequisites"], [a])
        self.assertEqual(graph["evidence"]["nodes"][0]["mode"], "reused")
        with self.assertRaises(ValueError):
            trace.certificate_graph("rev", [digest("absent")])
        trace.add(digest("c"), [b])
        with self.assertRaises(ValueError):
            trace.certificate_graph("rev", [b])

    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.out = self.root / "objects"
        self.out.mkdir()
        self.bank = self.root / "bank"
        self.graph = {"A": [], "B": ["A"], "C": []}
        self.keys = {m: "key-" + m for m in self.graph}
        for m in self.graph:
            (self.out / (m + ".olean")).write_bytes(m.encode())
        self.calls = []

    def obligations(self, *, fresh=False, bank=None, evidence=(), history=8):
        directory = bank or self.bank
        checks = Obligations(directory=directory, evidence_from=evidence,
                             history_limit=history, fresh=fresh)
        checks.bind_objects(SimpleNamespace(bank=checks.bank, keys=dict(self.keys)),
                            self.graph, self.out)
        return checks

    def check(self, name):
        self.calls.append(name)
        return "output-" + name

    def run_checks(self, o):
        for name, roots in (("fixtures", ["B"]), ("axioms", ["A", "B", "C"]),
                            ("blueprint", ["B"])):
            self.assertEqual(o.run(name, roots, lambda n=name: self.check(n)),
                             "output-" + name)
        o.publish()
        return o.results

    def test_warm_local_receipts_do_not_rewrite_payloads(self):
        from unittest.mock import patch
        self.run_checks(self.obligations())
        before = {p: p.stat().st_ino for p in self.bank.glob("*/output.txt")}
        with patch("lean_verification.replay_cache.EvidenceBank.publish", side_effect=AssertionError("unnecessary write")):
            self.assertEqual(set(self.run_checks(self.obligations()).values()), {"reused"})
        self.assertEqual(before, {p: p.stat().st_ino for p in self.bank.glob("*/output.txt")})

    def test_cold_warm_and_independent_change(self):
        self.assertEqual(set(self.run_checks(self.obligations()).values()), {"fresh"})
        self.assertEqual(set(self.run_checks(self.obligations()).values()), {"reused"})
        self.assertEqual(len(self.calls), 3)
        self.keys["C"] = "changed"
        (self.out / "C.olean").write_bytes(b"changed")
        self.assertEqual(self.run_checks(self.obligations()),
                         {"fixtures": "reused", "axioms": "fresh", "blueprint": "reused"})

    def test_transitive_dependency_and_artifact_bytes(self):
        self.run_checks(self.obligations())
        (self.out / "A.olean").write_bytes(b"changed")
        self.assertEqual(set(self.run_checks(self.obligations()).values()), {"fresh"})

    def test_split_ir_identity(self):
        self.run_checks(self.obligations())
        (self.out / "B.ir").write_bytes(b"new IR")
        self.assertEqual(set(self.run_checks(self.obligations()).values()), {"fresh"})

    def test_fresh_never_reuses(self):
        self.run_checks(self.obligations())
        self.assertEqual(set(self.run_checks(self.obligations(fresh=True)).values()), {"fresh"})

    def test_failure_and_unpublished_success(self):
        o = self.obligations()
        o.run("fixtures", ["B"], lambda: self.check("fixtures"))
        def fail():
            raise RuntimeError("fixture failed")
        with self.assertRaises(RuntimeError):
            o.run("axioms", ["A", "B", "C"], fail)
        self.assertFalse(self.bank.exists())
        self.assertEqual(set(self.run_checks(self.obligations()).values()), {"fresh"})

    def test_corruption_and_other_bank(self):
        self.run_checks(self.obligations())
        key = self.obligations().identity("fixtures", ["B"])
        path = self.bank / key / "output.txt"
        path.write_text("corrupt")
        dest = self.root / "other"
        self.assertEqual(self.run_checks(self.obligations(bank=dest, evidence=(self.bank,))),
                         {"fixtures": "fresh", "axioms": "reused", "blueprint": "reused"})
        self.assertEqual(path.read_text(), "corrupt")
        self.assertEqual(set(self.run_checks(self.obligations(bank=dest)).values()), {"reused"})

    def test_bounded_history(self):
        self.run_checks(self.obligations())
        self.keys["C"] = "changed"
        self.run_checks(self.obligations(history=0))
        self.assertEqual(len(list(self.bank.glob("*/receipt.json"))), 3)

    def test_common_bank_retains_both_kinds_and_rejects_wrong_kind(self):
        checks = self.obligations(history=0)
        from lean_verification.replay_cache import digest
        module_key = digest("module")
        checks.bank.publish(module_key, "module", "A", {"A.olean": self.out / "A.olean"})
        checks.run_input("static", "inputs", lambda: "passed")
        checks.publish()
        self.assertEqual(len(list(self.bank.glob("*/receipt.json"))), 2)
        self.assertIsNotNone(checks.bank.lookup(module_key, "module", "A", {"A.olean"}, {"A.olean"}))
        self.assertIsNone(checks.bank.lookup(module_key, "obligation", "A", {"A.olean"}, {"A.olean"}))

    def test_missing_object_fails_closed(self):
        (self.out / "A.olean").unlink()
        with self.assertRaises(ValueError):
            self.obligations().run("fixtures", ["B"], lambda: self.check("fixtures"))
        self.assertEqual(self.calls, [])


if __name__ == "__main__":
    unittest.main()
