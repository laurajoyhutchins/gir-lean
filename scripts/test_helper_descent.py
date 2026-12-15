"""Exercise actual Lean helper source round-tripping on a namespaced fixture."""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest

from lean_verification.inspection import TEMPLATE
from lean_verification.helper_descent import preview_helper


SOURCE = """-- π: untouched comment
namespace Demo
-- keep this too

def alpha (n : Nat) : Nat := (n + 100) * (n + 200) + (n + 300) * (n + 400) + (n + 500) * (n + 600) + 17
def beta (x : Nat) : Nat := (x + 100) * (x + 200) + (x + 300) * (x + 400) + (x + 500) * (x + 600) + 23
end Demo
"""


class HelperDescent(unittest.TestCase):
    def test_source_round_trip(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            env = dict(os.environ, LEAN_PATH=str(root))
            for name in ("AntiUnify", "DeclarationProposal"):
                (root / (name + ".lean")).write_bytes(TEMPLATE.with_name(name + ".lean").read_bytes())
            path = root / "Fixture.lean"
            path.write_text(SOURCE, encoding="utf-8")
            for name in ("AntiUnify", "DeclarationProposal", "Fixture"):
                subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
                               cwd=root, env=env, check=True, capture_output=True, text=True)
            (root / "Probe.lean").write_text(
                "import Fixture\nimport DeclarationProposal\nopen Lean Elab Command Meta\n"
                "set_option pp.fullNames true in\nrun_cmd liftTermElabM do\n"
                "  IO.println (← LeanVerification.AntiUnify.proposeDeclarations #[`Demo.alpha, `Demo.beta]).compress\n",
                encoding="utf-8")
            proposal = json.loads(subprocess.check_output(
                ["lean", "-j1", "-DwarningAsError=true", "Probe.lean"], cwd=root, env=env, text=True))
            self.assertEqual(proposal["status"], "kernel-checked")
            plan = proposal["sourcePlan"]
            self.assertEqual(plan["members"][0]["parameters"], ["n"])
            self.assertEqual(plan["members"][1]["parameters"], ["x"])
            module = SimpleNamespace(name="Fixture", path=path, options=("-DwarningAsError=true",))
            def preview(p):
                return preview_helper(root, module, path.read_bytes(), p, search_path=str(root))
            result = preview(plan)
            self.assertEqual(result["status"], "module-checked", result)
            self.assertEqual((result["before"]["tokens"], result["after"]["tokens"]), (98, 86))
            self.assertEqual(result["comparison"]["status"], "kernel-checked")
            self.assertIn("+def consolidated_alpha", result["patch"])
            self.assertIn("+def beta (x : Nat) : Nat := (Demo.consolidated_alpha x 23)", result["patch"])
            self.assertEqual(path.read_text(encoding="utf-8"), SOURCE)
            bad = copy.deepcopy(plan)
            bad["members"][1]["body"] = "Demo.consolidated_alpha x 24"
            rejected = preview(bad)
            self.assertEqual(rejected["status"], "not-verified", rejected)
            self.assertIn("not definitionally equal: Demo.beta", rejected["reason"])
            bad = copy.deepcopy(plan)
            bad["members"][1]["parameters"] = ["wrong"]
            self.assertEqual(preview(bad)["status"], "unsupported")


if __name__ == "__main__":
    unittest.main()
