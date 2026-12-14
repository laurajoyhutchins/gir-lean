"""External preparation coverage regression tests, with a fake Lake builder."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from girtools.external import Preparation, RECEIPT, requested_roots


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
        patch("girtools.external.observe_dependencies",
              side_effect=lambda root: self.observations.copy()).start()
        patch("girtools.external.context",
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

    def test_unpublished_and_malformed_receipt(self):
        prep = Preparation(self.root, ["A"])
        prep.run()
        self.assertFalse((self.packages / RECEIPT).exists())
        (self.packages / RECEIPT).write_text("{broken")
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

    def test_root_selection(self):
        from types import SimpleNamespace
        mods = {"GIR": SimpleNamespace(imports=["GIR.A", "Mathlib.X", "Lean.Meta"]),
                "GIR.A": SimpleNamespace(imports=["Mathlib.Y", "Mathlib.X", "Std.X"])}
        self.assertEqual(requested_roots(mods), ["Mathlib.X", "Mathlib.Y"])


if __name__ == "__main__":
    unittest.main()
