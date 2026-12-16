"""Exercise native compiler diagnostics without altering baseline objects."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from benchmark_compiled import observe_compiler
from lean_verification.replay_cache import file_hash
from lean_verification.resources import lean_command


class CompilerObservation(unittest.TestCase):
    def test_native_profile_and_ir(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            source = root / "Fixture.lean"
            source.write_text("def total (xs : List Nat) : Nat := xs.foldl Nat.add 0\n"
                              "theorem total_nil : total [] = 0 := rfl\n", encoding="utf-8")
            original = source.read_bytes()
            baseline = root / "Fixture.olean"
            env = dict(os.environ, LEAN_PATH=str(root))
            env.pop("LEAN_VERIFICATION_STRUCTURAL_DIR", None)
            options = ["-DwarningAsError=true"]
            subprocess.run(lean_command(*options, "-o", str(baseline), str(source), threads=1),
                           cwd=root, env=env, check=True, capture_output=True, text=True)
            digest = file_hash(baseline)
            destination = root / "observations"
            row = observe_compiler(root, source, destination, options, baseline, env, lake_env=False)
            self.assertFalse(row["acceptance_evidence"])
            self.assertEqual(set(row["passes"]), {"profile", "ir"})
            self.assertTrue(all(p["primary_bytes_match"] for p in row["passes"].values()))
            profile = destination / row["profile"]
            self.assertEqual(file_hash(profile), row["profile_sha256"])
            self.assertIsInstance(json.loads(profile.read_text())["threads"], list)
            c = destination / row["generated_c"]
            self.assertEqual(file_hash(c), row["generated_c_sha256"])
            self.assertIn("l_total", c.read_text())
            ir = destination / row["passes"]["ir"]["log"]
            self.assertIn("[Compiler.IR] [result]", ir.read_text())
            self.assertIn("def total", ir.read_text())
            self.assertEqual(source.read_bytes(), original)
            self.assertEqual(file_hash(baseline), digest)
            with self.assertRaises(FileExistsError):
                observe_compiler(root, source, destination, options, baseline, env, lake_env=False)


if __name__ == "__main__":
    unittest.main()
