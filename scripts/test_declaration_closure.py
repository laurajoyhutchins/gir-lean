"""Exercise the actual audit traversal on a small imported Lean environment."""
from pathlib import Path
import os
import subprocess
import tempfile
import unittest

from girtools.inspection import render
FIXTURE = """namespace GIR
inductive Tree where
  | leaf : Nat → Tree
  | branch : Tree → Tree → Tree
opaque f : Nat := 1
def count : Tree → Nat
  | .leaf n => n + f
  | .branch a b => count a + count b
theorem count_leaf (n : Nat) : count (.leaf n) = n + f := rfl
theorem proof_only : True := True.intro
theorem relay : True := proof_only
end GIR
"""


class DeclarationClosure(unittest.TestCase):
    def test_imported_environment(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "GIR").mkdir()
            (root / "GIR/Probe.lean").write_text(FIXTURE)
            env = dict(os.environ, LEAN_PATH=str(root))
            subprocess.run(["lean", "-o", "GIR/Probe.olean", "GIR/Probe.lean"],
                           cwd=root, env=env, check=True, capture_output=True)

            def audit(roots):
                body = render("closure", ["GIR.Probe"], ["GIR.Probe"], roots)
                (root / "Audit.lean").write_text(body)
                return subprocess.run(["lean", "Audit.lean"], cwd=root, env=env,
                                      capture_output=True, text=True)

            result = audit(["GIR.count_leaf", "GIR.Tree.rec", "GIR.relay"])
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            rows = [line.split("\t") for line in result.stdout.splitlines()]
            self.assertIn(["edge", "GIR.count_leaf", "GIR.count_leaf", "GIR.count"], rows)
            self.assertIn(["external", "GIR.count_leaf", "GIR.f", "OfNat.ofNat"], rows)
            self.assertIn(["edge", "GIR.Tree.rec", "GIR.Tree.rec", "GIR.Tree.branch"], rows)
            self.assertIn(["edge", "GIR.relay", "GIR.relay", "GIR.proof_only"], rows)
            for row in (r for r in rows if r[0] == "summary"):
                nodes = [r[3] for r in rows if r[:2] == ["node", row[1]]]
                external = {r[3] for r in rows if r[:2] == ["external", row[1]]}
                self.assertEqual(len(nodes), len(set(nodes)))
                self.assertEqual(int(row[2]), len(nodes))
                self.assertEqual(int(row[3]), len(external))
                self.assertEqual(row[4], "#[]")
            self.assertEqual(sum(r[0] == "summary" for r in rows), 3)
            # Schema 3 crosses a non-repository module and returns to GIR.
            (root / "Outside.lean").write_text("import GIR.Probe\ndef outside : True := GIR.proof_only\n")
            (root / "GIR/Bridge.lean").write_text("import Outside\ntheorem GIR.bridge : True := outside\n")
            for module in ("Outside", "GIR/Bridge"):
                subprocess.run(["lean", "-o", module + ".olean", module + ".lean"],
                               cwd=root, env=env, check=True, capture_output=True)
            body = render("acceptance", ["GIR.Bridge"], ["GIR.Probe", "GIR.Bridge"],
                          {"bridge": "GIR.bridge"})
            (root / "Audit.lean").write_text(body)
            expanded = subprocess.run(["lean", "Audit.lean"], cwd=root, env=env,
                                      capture_output=True, text=True)
            self.assertEqual(expanded.returncode, 0, expanded.stdout + expanded.stderr)
            self.assertIn("schema\t3", expanded.stdout)
            self.assertIn("edge\tbridge\toutside\tGIR.proof_only", expanded.stdout)
            self.assertIn("node\tbridge\tGIR.proof_only", expanded.stdout)
            report = root / "acceptance.tsv"
            progress = root / "progress.log"
            streamed = subprocess.run(["lean", "Audit.lean"], cwd=root,
                                      env=dict(env, GIR_INSPECT_REPORT=str(report),
                                               GIR_INSPECT_PROGRESS=str(progress)),
                                      capture_output=True, text=True)
            self.assertEqual(streamed.returncode, 0, streamed.stdout + streamed.stderr)
            # run_cmd captures IO.eprintln in the ordinary command output.
            # Compare every report row, excluding only the progress channel.
            expected = "\n".join(line for line in expanded.stdout.splitlines()
                                 if not line.startswith("Acceptance inspector: ")) + "\n"
            self.assertEqual(report.read_text(), expected)
            self.assertIn("completed bridge", progress.read_text())

            missing = audit(["GIR.missing"])
            self.assertNotEqual(missing.returncode, 0)
            self.assertIn("Missing repository audit root", missing.stdout + missing.stderr)

            for mode, expected in [("axioms", "Axiom audit: GIR.count_leaf"),
                                   ("statements", '"name":"GIR.count_leaf"')]:
                (root / "Audit.lean").write_text(render(mode, ["GIR.Probe"], ["GIR.Probe"]))
                result = subprocess.run(["lean", "Audit.lean"], cwd=root, env=env,
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(expected, result.stdout)

            (root / "GIR/Bad.lean").write_text("axiom forbidden : False\n")
            subprocess.run(["lean", "-o", "GIR/Bad.olean", "GIR/Bad.lean"],
                           cwd=root, env=env, check=True, capture_output=True)
            (root / "Audit.lean").write_text(render("axioms", ["GIR.Bad"], ["GIR.Bad"]))
            rejected = subprocess.run(["lean", "Audit.lean"], cwd=root, env=env,
                                      capture_output=True, text=True)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("Unauthorized axioms", rejected.stdout + rejected.stderr)


if __name__ == "__main__":
    unittest.main()
