"""Regression checks for the branch-independent focused selector."""
import unittest
from girtools.focused import select, affected_consumers


class FocusedTargets(unittest.TestCase):
    def targets(self, changes, old=None, new=None, probe=False, importers=()):
        return select(changes, (old or {}).__getitem__, (new or {}).__getitem__,
                      probe, lambda deleted: importers)

    def test_contract_targets(self):
        self.assertEqual(self.targets([("M", "GIR/Contract/Specification.lean"),
                                      ("M", "GIRTests/Contract/Counter.lean")]),
                         ["GIR.Contract.Specification", "GIRTests.Contract.Counter"])
        self.assertEqual(affected_consumers(["GIR.Contract.Specification"], {
            "GIR.Contract.Specification": "def input := 0\n",
            "GIR.Contract.Encoding": "import GIR.Contract.Specification\ndef parse := input\n",
            "GIRTests.Contract.Counter": "import GIR.Contract.Encoding\n#guard parse == 0\n",
            "GIR.Complexity.Final": "import GIR.Contract.Encoding\ntheorem ok : True := trivial\n",
        }), ["GIR.Complexity.Final", "GIR.Contract.Encoding", "GIR.Contract.Specification", "GIRTests.Contract.Counter"])

    def test_reverse_dependencies(self):
        sources = {
            "GIR.A": "def x := 1\n",
            "GIR.B": "import GIR.A\ndef y := x\n",
            "GIR": "import GIR.B\n",
            "GIRTests.C": "import GIR\nexample : True := trivial\n",
            "GIR.D": "def z := 3\n",
        }
        self.assertEqual(affected_consumers(["GIR.A"], sources),
                         ["GIR.A", "GIR.B", "GIRTests.C"])
        self.assertEqual(affected_consumers(["GIR.D"], sources), ["GIR.D"])

    def test_setup_action_change(self):
        self.assertEqual(self.targets([("M", ".github/actions/setup-lean/action.yml")]),
                         ["GIR", "GIRTests"])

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

    def test_retirement_metadata_and_blueprint(self):
        path = "scripts/girtools/boundaries.py"
        before = "acceptance_replacements = {}"
        after = 'acceptance_replacements = {"GIR.A": "GIR.B"}'
        self.assertEqual(self.targets([("D", "GIR/A.lean"), ("A", "GIR/B.lean"), ("M", path)],
                                      {path: before}, {path: after}), ["GIR.B"])
        self.assertEqual(self.targets([("M", "blueprint/src/chapters/x.tex")]), ["GIR"])
        self.assertEqual(self.targets([("D", "GIR/A.lean")]), ["GIR", "GIRTests"])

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
                         ("M", "GIR/A.lean")]), ["GIR", "GIR.A", "GIRTests"])


if __name__ == "__main__":
    unittest.main()
