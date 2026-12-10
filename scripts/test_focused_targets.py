"""Regression checks for the branch-independent focused selector."""
import unittest
from focused_targets import select


class FocusedTargets(unittest.TestCase):
    def targets(self, changes, old=None, new=None, probe=False, importers=()):
        return select(changes, (old or {}).__getitem__, (new or {}).__getitem__,
                      probe, lambda deleted: importers)

    def test_stacked_change(self):
        self.assertEqual(self.targets([("M", "GIR/Algebra/PolynomialMass.lean")]),
                         ["GIR.Algebra.PolynomialMass"])

    def test_additive_root(self):
        self.assertEqual(self.targets([("M", "GIR.lean")],
            {"GIR.lean": "import GIR.A\n"},
            {"GIR.lean": "import GIR.A\nimport GIR.B\n"}), ["GIR.B"])

    def test_repaired_root_comment(self):
        self.assertEqual(self.targets([("M", "GIR.lean")],
            {"GIR.lean": "/-! Old header -/\nimport GIR.A\n"},
            {"GIR.lean": "/- New header -/\nimport GIR.A\nimport GIR.B\n"}), ["GIR.B"])

    def test_root_removal(self):
        self.assertEqual(self.targets([("M", "GIR.lean")],
            {"GIR.lean": "import GIR.A\n"},
            {"GIR.lean": "import GIR.B\n"}), ["GIR", "GIRTests"])

    def test_safe_rename(self):
        self.assertEqual(self.targets([("D", "GIR/A.lean"), ("A", "GIR/B.lean")]),
                         ["GIR.B"])

    def test_dangling_import(self):
        with self.assertRaises(SystemExit):
            self.targets([("D", "GIR/A.lean")], importers=("GIR/B.lean",))

    def test_probe(self):
        self.assertEqual(self.targets([("A", "vendor/anthropic/AnthropicProbe.lean")],
                         probe=True), ["AnthropicProbe"])

    def test_global_config(self):
        self.assertEqual(self.targets([("M", "lean-toolchain")], probe=True),
                         ["AnthropicProbe", "GIR", "GIRTests"])

    def test_workflow_and_proof(self):
        self.assertEqual(self.targets([("M", ".github/workflows/complexity-focused.yml"),
                         ("M", "GIR/A.lean")]), ["GIR.A"])


if __name__ == "__main__":
    unittest.main()
