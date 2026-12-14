"""End-to-end qualification of an unrelated Lean library (no Mathlib)."""
import hashlib
import json
import time
import os
from pathlib import Path
import subprocess
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

ENGINE = Path(__file__).resolve().parent
REPO = ENGINE.parent


class GenericIntegration(unittest.TestCase):
    def test_independent_project(self):
        with TemporaryDirectory() as tmp:
            workspace = Path(tmp)
            root = workspace / 'project'
            root.mkdir()
            source = workspace / 'package'
            shutil.copytree(REPO / 'packages/lean-verification', source, ignore=shutil.ignore_patterns('__pycache__', 'build', '*.egg-info', 'dist'))
            installed = workspace / 'installed'
            def run(*args, check=True, env=None):
                result = subprocess.run(args, cwd=root, text=True, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT, env=env)
                if check and result.returncode:
                    self.fail(result.stdout)
                return result
            def write(path, data):
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(data)
            def commit():
                run("git", "add", ".")
                run("git", "-c", "user.name=Fixture", "-c",
                    "user.email=fixture@example.invalid", "commit", "-qm", "fixture")
            # Build and install the package independently of GIR's import path.
            run(sys.executable, "-m", "pip", "install", "--no-deps", "--no-build-isolation",
                "--target", str(installed), str(source))
            installed_env = dict(os.environ, PYTHONPATH=str(installed))
            probe = run(sys.executable, "-c",
                        "import lean_verification; print(lean_verification.__file__)",
                        env=installed_env)
            self.assertTrue(Path(probe.stdout.strip()).is_relative_to(installed))
            self.assertTrue((installed / "lean_verification/lean/ReplayPlan.lean").is_file())
            self.assertTrue((installed / "lean_verification/lean/ExternalImports.lean").is_file())
            self.assertTrue((installed / "lean_verification/lean/Inspect.lean").is_file())
            run("git", "init", "-q")
            write(".gitignore", ".lake/\n")
            write("lean-toolchain", (REPO / "lean-toolchain").read_text())
            write("lakefile.toml", 'name = "algebra_fixture"\ndefaultTargets = ["Example"]\n[[lean_lib]]\nname = "Example"\n')
            write("Example.lean", "import Example.Basic\nimport Example.Other\ntheorem example_identity : f 1 = 2 := rfl\n")
            write("Example/Basic.lean", "def f (n : Nat) := n + 1\n")
            write("Example/Other.lean", "theorem other_identity : 3 = 3 := rfl\n")
            config = {"libraries": [{"source_dir": ".", "globs": ["Example.lean", "Example/**/*.lean"]}],
                      "targets": ["Example"]}
            write("lean-verification.json", json.dumps(config))
            run("lake", "update")
            commit()
            def qualify(label, mode="incremental", check=True):
                output = root / ".lake" / (label + ".json")
                options = ["--log-dir", str(root / ".lake" / label)] if mode == "full" else []
                result = run(sys.executable, "-m", "lean_verification", "--root", str(root),
                             mode, "--report", str(output), *options, check=check, env=installed_env)
                print(label, result.stdout, flush=True)
                if not check:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse(output.exists())
                    return
                return json.loads(output.read_text())["evidence"]["verification"]
            cold = qualify("cold")
            self.assertEqual((cold["fresh_modules"], cold["reused_modules"]), (3, 0))
            warm = qualify("warm")
            self.assertEqual((warm["fresh_modules"], warm["reused_modules"]), (0, 3))
            self.assertEqual(warm["obligations"]["transitive-axioms"], "reused")
            write("Example/Basic.lean", "def f (n : Nat) := 1 + n\n")
            commit()
            edited = qualify("edit")
            self.assertEqual((edited["fresh_modules"], edited["reused_modules"]), (2, 1))
            # This full test must originate from a cold local package build:
            # incremental verification uses its own artifact bank, not Lake.
            lake_objects = root / ".lake/build/lib/lean"
            self.assertFalse(list(lake_objects.rglob("*.olean")))
            before_sources = {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                              for p in root.rglob("*.lean") if ".lake" not in p.relative_to(root).parts}
            full = qualify("full", "full")
            after_sources = {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                             for p in root.rglob("*.lean") if ".lake" not in p.relative_to(root).parts}
            self.assertEqual(before_sources, after_sources)
            self.assertEqual((full["fresh_modules"], full["reused_modules"]), (3, 0))
            self.assertEqual(full["coverage"]["reused"], 0)
            comparison = json.loads((root / ".lake/full/lake-replay-comparison.json").read_text())
            self.assertEqual(comparison["module_count"], 3)
            self.assertEqual(comparison["counts"]["missing-primary"], 0)
            self.assertEqual(sum(comparison["counts"].values()), 3)
            self.assertEqual(comparison["lake_only_primary_artifacts"], [])
            workspace_report = json.loads((root / ".lake/full/lake-workspace-comparison.json").read_text())
            self.assertEqual(workspace_report["lake_module_count"], 3)
            self.assertEqual(workspace_report["replay_module_count"], 3)
            self.assertEqual(workspace_report["lake_only_modules"], [])
            # The replay intentionally enforces a stricter warning policy.
            for row in workspace_report["modules"].values():
                self.assertEqual(row["differences"], ["options"])
                self.assertEqual(row["lake_candidates"][0]["options"], {})

            # Compare one dependency-free local module under controlled compiler
            # inputs. Do not require reproducible bytes: package identifiers,
            # output facets and serialization may affect them.
            leaf = root / "Example/Basic.lean"
            built = root / ".lake/build/lib/lean/Example/Basic.olean"
            setups = list((root / ".lake/build").rglob("Basic.setup.json"))
            self.assertEqual(len(setups), 1)
            setup = json.loads(setups[0].read_text())
            self.assertEqual(setup["name"], "Example.Basic")
            self.assertEqual(setup["options"], {})
            scratch = workspace / "controlled"
            scratch.mkdir()
            variants = {
                "plain": [],
                "strict_warnings": ["-DwarningAsError=true"],
                "lake_setup": ["--setup", str(setups[0])],
            }
            hashes = {"lake": hashlib.sha256(built.read_bytes()).hexdigest()}
            for name, flags in variants.items():
                target = scratch / (name + ".olean")
                run("lake", "env", "lean", "--root=" + str(root), "-j1",
                    *flags, "-o", str(target), str(leaf))
                hashes[name] = hashlib.sha256(target.read_bytes()).hexdigest()
            print("Controlled leaf artifact hashes: " + json.dumps(hashes), flush=True)

            # Experimental independent kernel rechecking of Lake's compiled
            # declarations, without repeating source elaboration. Never a
            # substitute for source replay in the qualification policy.
            started = time.monotonic()
            checked = run("lake", "env", "leanchecker", "--verbose", "Example")
            elapsed = time.monotonic() - started
            checked_modules = {line.removeprefix("replaying ").strip()
                               for line in checked.stdout.splitlines()
                               if line.startswith("replaying ")}
            self.assertEqual(checked_modules, {"Example", "Example.Basic", "Example.Other"})
            print(f"Compiled kernel recheck: {elapsed:.3f}s for {len(checked_modules)} modules",
                  flush=True)
            helper = installed / "lean_verification/lean/CompiledCoverage.lean"
            coverage = workspace / "compiled-coverage.json"
            artifacts = [root / ".lake/build/lib/lean" / (name.replace(".", "/") + ".olean")
                         for name in sorted(checked_modules)]
            run("lake", "env", "lean", "--run", str(helper), str(coverage),
                *map(str, artifacts))
            rows = json.loads(coverage.read_text())
            self.assertEqual(len(rows), 3)
            eligible = {name for row in rows for name in row["eligible"]}
            self.assertTrue({"f", "example_identity", "other_identity"} <= eligible)
            self.assertFalse(any(row["skipped"] for row in rows))

            # A deliberately unsafe declaration is legal Lean but outside the
            # coverage of Kernel.Environment.replay. Never count it as checked.
            write("Example/Other.lean", "unsafe def unchecked : Nat := 3\ntheorem other_identity : 3 = 3 := rfl\n")
            run("lake", "--rehash", "build", "Example")
            run("lake", "env", "lean", "--run", str(helper), str(coverage),
                *map(str, artifacts))
            rows = json.loads(coverage.read_text())
            skipped = {item["name"]: item for row in rows for item in row["skipped"]}
            self.assertTrue(skipped["unchecked"]["unsafe"])
            print("Compiled declaration coverage identifies unsafe exclusions", flush=True)
            write("Example/Other.lean", "theorem other_identity : 3 = 3 := rfl\n")

            write("Example/Basic.lean", "axiom bad : False\ndef f (n : Nat) := 1 + n\n")
            commit()
            qualify("bad-axiom", check=False)
            write("Example/Basic.lean", "def f (n : Nat) := 1 + n\n")
            write("Outside.lean", "theorem hidden : True := trivial\n")
            commit()
            qualify("unregistered", check=False)


if __name__ == "__main__":
    unittest.main()
