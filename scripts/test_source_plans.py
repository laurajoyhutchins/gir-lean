"""Do not mistake compiler-generated recursion bodies for source plans."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from lean_verification.inspection import discover


class SourcePlans(unittest.TestCase):
    def test_hygienic_recursive_binders_are_not_source_rewrites(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Fixture.lean").write_text("""def chain (x : Nat → Bool) : Nat → List Nat → Bool
  | a,[] => !x a || x a
  | a,b::rest => (!x a || x b) && chain x b rest

def path (x : Nat → Bool) : Nat → List Nat → Bool
  | _,[] => true
  | a,b::rest => (!x a || x b) && path x b rest

def left (n : Nat) : Nat := Nat.add (Nat.succ n) 17
def right (n : Nat) : Nat := Nat.add (Nat.succ n) 23
""", encoding="utf-8")
            env = dict(os.environ, LEAN_PATH=str(root))
            subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", "Fixture.olean", "Fixture.lean"],
                           cwd=root, env=env, check=True, capture_output=True, text=True)
            report = discover(root, ["Fixture"], propose=True, env=env)
            proposals = {frozenset(m["name"] for m in g["members"]): g["proposal"]
                         for g in report["groups"]}
            recursive = proposals[frozenset(("chain", "path"))]
            self.assertEqual(recursive["status"], "kernel-checked")
            self.assertIsNone(recursive["sourcePlan"])
            plain = proposals[frozenset(("left", "right"))]
            self.assertEqual(plain["status"], "kernel-checked")
            self.assertIsNotNone(plain["sourcePlan"])


if __name__ == "__main__":
    unittest.main()
