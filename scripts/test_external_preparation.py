"""External preparation coverage regression tests, with a fake Lake builder."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import girtools  # use the engine in this checkout
from lean_verification.external import Preparation, RECEIPT, requested_roots, environment_identity


class ExternalTests(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.packages = self.root / ".lake/packages"
        self.lib = self.packages / "dep/.lake/build/lib/lean"
        self.lib.mkdir(parents=True)
        self.calls = []
        self.identity = "pinned"
        self.observations = {"dep": {"expected": "abc", "head": "abc",
                                     "own_worktree": True, "clean": True}}
        self.addCleanup(patch.stopall)
        patch("lean_verification.external.observe_dependencies",
              side_effect=lambda root: self.observations.copy()).start()
        patch("lean_verification.external.context",
              side_effect=lambda root, obs: self.identity).start()
        patch.object(Preparation, "build", autospec=True,
                     side_effect=lambda instance, roots: self.build(roots)).start()

    def artifact(self, root):
        return self.lib / (root.replace(".", "/") + ".olean")

    def build(self, roots):
        self.calls.append(list(roots))
        for root in roots:
            path = self.artifact(root)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(("checked-" + root).encode())

    def run_prepare(self, roots, fresh=False):
        prep = Preparation(self.root, roots, fresh=fresh)
        result = prep.run()
        prep.publish()
        return result

    def test_cold_warm_extend_and_subset(self):
        self.assertEqual(self.run_prepare(["A"])["mode"], "fresh")
        self.assertEqual(self.run_prepare(["A"])["mode"], "reused")
        self.assertEqual(self.run_prepare(["A", "B"])["mode"], "extended")
        self.assertEqual(self.run_prepare(["B"])["mode"], "reused")
        self.assertEqual(self.calls, [["A"], ["B"]])

    def test_deleted_or_modified_artifact_invalidates_coverage(self):
        self.run_prepare(["A", "B"])
        self.artifact("B").unlink()
        self.assertEqual(self.run_prepare(["A", "B"])["mode"], "fresh")
        self.artifact("A").write_bytes(b"changed")
        self.assertEqual(self.run_prepare(["A", "B"])["mode"], "fresh")
        self.assertEqual(self.calls, [["A", "B"]] * 3)

    def test_context_change_and_full_qualification(self):
        self.run_prepare(["A"])
        self.identity = "new-lock"
        self.assertEqual(self.run_prepare(["A"])["mode"], "fresh")
        self.assertEqual(self.run_prepare(["A"], fresh=True)["mode"], "fresh")
        self.assertEqual(self.calls, [["A"]] * 3)

    def test_combined_package_build_requests_every_root_fresh(self):
        self.run_prepare(["A"])
        combined = []
        def build_all(roots):
            combined.append(list(roots))
            self.build(roots)
        prep = Preparation(self.root, ["A", "B"], fresh=True)
        result = prep.run(build_all=build_all)
        self.assertEqual(combined, [["A", "B"]])
        self.assertEqual(self.calls, [["A"], ["A", "B"]])
        self.assertEqual(result["mode"], "fresh")
        self.assertEqual(result["built_roots"], 2)
        prep.publish()

    def test_combined_package_build_runs_even_without_external_roots(self):
        combined = []
        prep = Preparation(self.root, [], fresh=True)
        self.assertEqual(prep.run(build_all=combined.append)["built_roots"], 0)
        self.assertEqual(combined, [[]])
        self.assertEqual(self.calls, [])

    def test_combined_package_build_rejects_missing_root_and_context_change(self):
        prep = Preparation(self.root, ["A"], fresh=True)
        with self.assertRaisesRegex(RuntimeError, "did not prepare"):
            prep.run(build_all=lambda roots: None)
        def changed(roots):
            self.build(roots)
            self.identity = "changed"
        with self.assertRaisesRegex(RuntimeError, "inputs changed"):
            prep.run(build_all=changed)
        self.assertFalse((self.packages / RECEIPT).exists())
        with self.assertRaisesRegex(ValueError, "requires fresh"):
            Preparation(self.root, ["A"]).run(build_all=self.build)

    def test_unpublished_and_malformed_receipt(self):
        prep = Preparation(self.root, ["A"])
        prep.run()
        self.assertFalse((self.packages / RECEIPT).exists())
        (self.packages / RECEIPT).write_text("{broken")
        self.assertEqual(self.run_prepare(["A"])["mode"], "fresh")

    def test_common_receipt_detects_payload_corruption(self):
        import json
        from lean_verification.external import read_receipt
        self.run_prepare(["A"])
        path = self.packages / RECEIPT
        record = json.loads(path.read_text())
        self.assertEqual(record["kind"], "preparation")
        record["evidence"]["data"]["roots"].append("B")
        path.write_text(json.dumps(record))
        self.assertIsNone(read_receipt(path))
        self.assertEqual(self.run_prepare(["A"])["mode"], "fresh")

    def test_detect_change_before_publication(self):
        prep = Preparation(self.root, ["A"])
        prep.run()
        self.artifact("A").write_bytes(b"altered")
        with self.assertRaises(RuntimeError):
            prep.publish()
        self.assertFalse((self.packages / RECEIPT).exists())

    def test_dirty_dependency_fails_before_build(self):
        self.observations["dep"]["clean"] = False
        with self.assertRaises(SystemExit):
            Preparation(self.root, ["A"]).run()
        self.assertEqual(self.calls, [])

    def test_warm_inventory_scanned_once_before_publication(self):
        self.run_prepare(["A"])
        from lean_verification.external import artifact_inventory
        with patch("lean_verification.external.artifact_inventory", wraps=artifact_inventory) as walk:
            prep = Preparation(self.root, ["A"])
            prep.run()
            self.assertEqual(walk.call_count, 1)
            prep.publish()
            self.assertEqual(walk.call_count, 2)

    def test_environment_identity_binds_objects_not_traces_or_stamps(self):
        self.run_prepare(["A"])
        prep = Preparation(self.root, ["A"])
        prep.run()
        key = environment_identity(prep.data, ["package:dep"])
        prep.data["artifacts"]["dep/.lake/build/lib/lean/A.trace"] = {
            "stamp": [1], "sha256": "different trace"}
        self.assertEqual(key, environment_identity(prep.data, ["package:dep"]))
        prep.data["artifacts"]["dep/.lake/build/lib/lean/A.olean"]["stamp"] = [123]
        self.assertEqual(key, environment_identity(prep.data, ["package:dep"]))
        self.assertNotEqual(key, environment_identity(prep.data, ["lean-sysroot", "package:dep"]))
        prep.data["artifacts"]["dep/.lake/build/lib/lean/A.olean"]["sha256"] = "new object"
        self.assertNotEqual(key, environment_identity(prep.data, ["package:dep"]))

    def test_qualified_environment_rejects_artifact_change(self):
        from lean_verification.external import qualified_environment
        self.run_prepare(["A"])
        first = qualified_environment(self.root)
        self.assertEqual(qualified_environment(self.root), first)
        self.artifact("A").write_bytes(b"altered")
        with self.assertRaises(RuntimeError):
            qualified_environment(self.root)

    def test_root_selection(self):
        from types import SimpleNamespace
        mods = {"GIR": SimpleNamespace(imports=["GIR.A", "Mathlib.X", "Lean.Meta"]),
                "GIR.A": SimpleNamespace(imports=["Mathlib.Y", "Mathlib.X", "Std.X"])}
        self.assertEqual(requested_roots(mods), ["Mathlib.X", "Mathlib.Y"])


if __name__ == "__main__":
    unittest.main()
