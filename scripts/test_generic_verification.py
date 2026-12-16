"""End-to-end qualification of an unrelated Lean library (no Mathlib)."""
import hashlib
import json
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
    def test_catalog_replay_transaction(self):
        import sqlite3
        from contextlib import closing
        # CI invokes this file directly, without an installed package or PYTHONPATH.
        package_source = str(REPO / "packages/lean-verification/src")
        sys.path.insert(0, package_source)
        self.addCleanup(sys.path.remove, package_source)
        from lean_verification.catalog_analysis import compare, dependency_identities, snapshot

        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            env = dict(os.environ, PYTHONPATH=str(REPO / "packages/lean-verification/src"))
            def run(*args):
                result = subprocess.run(args, cwd=root, env=env, text=True,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                self.assertEqual(result.returncode, 0, result.stdout)
                return result.stdout
            def commit():
                run("git", "add", ".")
                run("git", "-c", "user.name=Fixture", "-c",
                    "user.email=fixture@example.invalid", "commit", "-qm", "fixture")
            run("git", "init", "-q")
            (root / ".gitignore").write_text(".lake/\n")
            (root / "lean-toolchain").write_text((REPO / "lean-toolchain").read_text())
            (root / "lakefile.lean").write_text(
                "import Lake\nopen Lake DSL\npackage fixture\n"
                "lean_lib Example where\n  leanOptions := #[⟨`warningAsError, true⟩]\n")
            (root / "Example").mkdir()
            (root / "Example/Other.lean").write_text(
                "module\npublic section\n@[expose, noinline] def stable (n : Nat) := n + 2\n")
            source = root / "Example.lean"
            original = ("module\npublic import Example.Other\npublic section\n@[noinline] def fast (n : Nat) := n + 1\n"
                        "def caller (n : Nat) := fast n\ntheorem fact : True := True.intro\n")
            source.write_text(original)
            run("lake", "update")
            commit()
            catalog = root / ".lake/declarations.sqlite"
            def qualify(*options, destination=catalog):
                return run(sys.executable, "-m", "lean_verification", "--root", str(root),
                           *options, "--catalog-out", str(destination))
            def keys():
                with closing(sqlite3.connect(catalog)) as db:
                    return [r[0] for r in db.execute("SELECT id FROM snapshot ORDER BY rowid")]
            def metrics(output):
                return json.loads(next(line.split(": ", 1)[1] for line in output.splitlines()
                                       if line.startswith("Declaration catalog metrics: ")))
            initial = qualify("incremental")
            self.assertIn("2 fresh / 0 reused / 2 total", initial)
            self.assertEqual(metrics(initial)["mode"], "fresh")
            first, = keys()
            warm = qualify("incremental")
            self.assertIn("0 fresh / 2 reused / 2 total", warm)
            self.assertEqual(metrics(warm)["mode"], "snapshot-reuse")
            self.assertEqual(metrics(warm)["inspection_seconds"], 0)
            self.assertEqual(keys(), [first])
            source.write_text(original.replace("n + 1", "n + 3") +
                              "set_option allowUnsafeReducibility true in\nattribute [irreducible] stable\n")
            commit()
            edited = qualify("incremental")
            self.assertIn("1 fresh / 1 reused / 2 total", edited)
            self.assertEqual(metrics(edited)["mode"], "partial-expression-reuse")
            self.assertEqual(metrics(edited)["expression_modules_reused"], 1)
            self.assertEqual(metrics(edited)["expression_declarations_reused"], 1)
            self.assertEqual(metrics(edited)["expression_declarations_observed"], 3)
            self.assertEqual(metrics(edited)["ir_modules_reused"], 1)
            self.assertEqual(metrics(edited)["ir_modules_observed"], 1)
            _, second = keys()
            with closing(sqlite3.connect(catalog)) as db:
                report = dependency_identities(db, second)
                self.assertEqual(report["snapshot"]["replay_binding"]["method"], "source-replay")
                self.assertEqual(len(report["declarations"]), 4)
                self.assertEqual(len(report["executable_identities"]["symbols"]), 6)
                before = snapshot(db, first)["replay_binding"]["lowered_ir"]["modules"]["Example.Other"]
                after = snapshot(db, second)["replay_binding"]["lowered_ir"]["modules"]["Example.Other"]
                self.assertEqual(before, after)
                from lean_verification.catalog_analysis import declarations
                self.assertEqual(declarations(db, second)["stable"]["kernel_metadata"]["fields"]["reducibility"],
                                 "[irreducible]")
                self.assertNotEqual(declarations(db, first)["stable"]["kernel_metadata"],
                                    declarations(db, second)["stable"]["kernel_metadata"])
                changes = compare(db, first, second)["lowered_ir_comparison"]
                self.assertEqual([r["new"]["symbol"]["display"] for r in changes["changed"]], ["fast"])
                self.assertEqual({r["symbol"]["display"] for r in changes["transitive_identity_changes"]},
                                 {"fast", "caller", "fast._boxed", "caller._boxed"})
                self.assertEqual(changes["affected_linked_declarations_new"], ["caller", "fast"])
            # A fresh observation of the same qualified objects must have the
            # exact same canonical identity as the partial-reuse observation.
            independent = root / ".lake/independent.sqlite"
            full_observation = qualify("incremental", destination=independent)
            self.assertEqual(metrics(full_observation)["mode"], "fresh")
            self.assertIn("Declaration catalog snapshot: " + second, full_observation)
            self.assertIn("Qualified compilation: 2 modules; no source replay",
                          qualify("full", "--qualify-compilation", "--log-dir", str(root / ".lake/cold-log")))
            _, _, cold = keys()
            with closing(sqlite3.connect(catalog)) as db:
                binding = snapshot(db, cold)["replay_binding"]
                self.assertEqual(binding["method"], "lake-compilation")
                self.assertIsNotNone(binding["compilation_key"])
                self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])

    def test_compilation_is_qualification(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            env = dict(os.environ, PYTHONPATH=str(REPO / "packages/lean-verification/src"))
            def run(*args, check=True):
                result = subprocess.run(args, cwd=root, env=env, text=True,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if check:
                    self.assertEqual(result.returncode, 0, result.stdout)
                return result
            def commit():
                run("git", "add", ".")
                run("git", "-c", "user.name=Fixture", "-c",
                    "user.email=fixture@example.invalid", "commit", "-qm", "fixture")
            run("git", "init", "-q")
            (root / ".gitignore").write_text(".lake/\n")
            (root / "lean-toolchain").write_text((REPO / "lean-toolchain").read_text())
            (root / "lakefile.lean").write_text(
                "import Lake\nopen Lake DSL\npackage fixture\n"
                "lean_lib Example where\n  leanOptions := #[⟨\u0060warningAsError, true⟩]\n")
            (root / "Example.lean").write_text("theorem example_identity : 1 = 1 := rfl\n")
            run("lake", "update")
            commit()

            def qualify(label, check=True):
                output = root / ".lake" / (label + ".json")
                result = run(sys.executable, "-m", "lean_verification", "--root", str(root),
                             "full", "--qualify-compilation", "--log-dir",
                             str(root / ".lake" / label), "--report", str(output), check=check)
                if not check:
                    self.assertNotEqual(result.returncode, 0, result.stdout)
                    self.assertFalse(output.exists())
                    return result.stdout
                self.assertIn("Qualified compilation: 1 modules; no source replay", result.stdout)
                self.assertNotIn("Starting Example", result.stdout)
                evidence = json.loads(output.read_text())["evidence"]["verification"]
                self.assertEqual(evidence["compilation_method"], "cold-lake-compilation")
                self.assertEqual(evidence["coverage"]["reused"], 0)
                self.assertEqual(evidence["obligations"]["transitive-axioms"], "fresh")
                self.assertEqual(evidence["obligations"]["lake-compilation"], "fresh")
                self.assertIn("Example.olean", evidence["compilation_transaction"]["artifacts"])
                return evidence

            observed = qualify("compiled")
            self.assertEqual(observed["fresh_modules"], 1)
            self.assertIn("empty local Lake build directory", qualify("warm", check=False))
            # The old source-replay path cannot reuse a compilation receipt.
            replay = root / ".lake/replay.json"
            run(sys.executable, "-m", "lean_verification", "--root", str(root),
                "incremental", "--report", str(replay))
            self.assertEqual(json.loads(replay.read_text())["evidence"]["verification"]["fresh_modules"], 1)
            shutil.rmtree(root / ".lake/build")
            (root / "Example.lean").write_text("axiom bad : False\ntheorem invalid : False := bad\n")
            commit()
            qualify("bad-axiom", check=False)
            shutil.rmtree(root / ".lake/build", ignore_errors=True)
            (root / "Example.lean").write_text("theorem invalid : False := by trivial\n")
            commit()
            qualify("bad-source", check=False)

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
            installed_env = dict(os.environ, PYTHONPATH=str(installed),
                                 LEAN_VERIFICATION_CHECKER_THREADS="1")
            probe = run(sys.executable, "-c",
                        "import lean_verification; print(lean_verification.__file__)",
                        env=installed_env)
            self.assertTrue(Path(probe.stdout.strip()).is_relative_to(installed))
            self.assertTrue((installed / "lean_verification/lean/ReplayPlan.lean").is_file())
            self.assertTrue((installed / "lean_verification/lean/LakeWorkspace.lean").is_file())
            self.assertTrue((installed / "lean_verification/lean/WorkspaceExport.lean").is_file())
            self.assertTrue((installed / "lean_verification/lean/ExternalImports.lean").is_file())
            self.assertTrue((installed / "lean_verification/lean/Inspect.lean").is_file())
            run("git", "init", "-q")
            write(".gitignore", ".lake/\n")
            write("lean-toolchain", (REPO / "lean-toolchain").read_text())
            write("lakefile.toml", 'name = "algebra_fixture"\ndefaultTargets = ["Example"]\n[[lean_lib]]\nname = "Example"\n')
            write("Example.lean", "import Example.Basic\nimport Example.Other\ntheorem example_identity : f 1 = 2 := rfl\n")
            write("Example/Basic.lean", "def f (n : Nat) := n + 1\n")
            write("Example/Other.lean", "theorem other_identity : 3 = 3 := rfl\n")
            run("lake", "update")
            commit()
            # Exercise native discovery without constructing the Python catalog.
            run(sys.executable, "-c", """
from pathlib import Path
from lean_verification.input_manifest import InputManifest
from lean_verification.workspace import resolve_workspace
root = Path.cwd()
manifest = InputManifest.capture(root)
resolved = resolve_workspace(root, manifest, manifest.source - {"lakefile.lean"})
assert resolved.targets == ("Example",)
assert resolved.graph() == {"Example": ["Example.Basic", "Example.Other"],
                            "Example.Basic": [], "Example.Other": []}
assert all(not m.options for m in resolved.modules.values())
""", env=installed_env)
            def qualify(label, mode="incremental", check=True):
                output = root / ".lake" / (label + ".json")
                options = ["--log-dir", str(root / ".lake" / label), "--benchmark-compiled"] if mode == "full" else []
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

            benchmark = json.loads((root / ".lake/full/compiled-kernel-benchmark.json").read_text())
            self.assertNotIn("error", benchmark)
            self.assertFalse(benchmark["acceptance_evidence"])
            self.assertEqual(benchmark["checker_threads"], 1)
            self.assertEqual(benchmark["modules"], ["Example", "Example.Basic", "Example.Other"])
            self.assertEqual(benchmark["eligible_declarations"], 3)
            self.assertGreater(benchmark["kernel_check_wall_seconds"], 0)
            self.assertGreaterEqual(benchmark["total_wall_seconds"],
                                    benchmark["kernel_check_wall_seconds"])

            provenance = benchmark["cold_build_transaction"]
            self.assertEqual(provenance["artifacts"], benchmark["artifacts"])
            self.assertEqual(len(provenance["build_log_sha256"]), 64)
            # A real signal termination must be recorded as failure, not retried
            # or confused with a mathematical rejection.
            crash = run(sys.executable, "-c", """
import os
from pathlib import Path
import sys
from lean_verification.compiled import run_checker
run_checker([sys.executable, "-c",
             "import os, signal, resource; resource.setrlimit(resource.RLIMIT_CORE, (0, 0)); "
             "print('diagnostic marker', flush=True); "
             "os.kill(os.getpid(), signal.SIGSEGV)"],
            cwd=Path.cwd(), env=os.environ)
""", env=installed_env, check=False)
            self.assertNotEqual(crash.returncode, 0)
            self.assertIn("SIGSEGV", crash.stdout)
            self.assertIn("threads=1", crash.stdout)
            self.assertIn("diagnostic marker", crash.stdout)
            # Substitute a different, valid compiled object. The artifact
            # must be rejected before the native kernel checker is invoked.
            original = built.read_bytes()
            try:
                built.write_bytes((scratch / "plain.olean").read_bytes())
                self.assertNotEqual(built.read_bytes(), original)
                rejected = run(sys.executable, "-c", """
import json
from pathlib import Path
from lean_verification.compiled import recheck
from lean_verification.input_manifest import InputManifest
root = Path.cwd()
manifest = InputManifest.capture(root)
p = json.loads((root / ".lake/full/compiled-kernel-benchmark.json").read_text())
recheck(root, root / ".lake/build/lib/lean", p["modules"], [], root,
        validate_inputs=manifest.validate_current,
        build_provenance=p["cold_build_transaction"], manifest=manifest)
""", env=installed_env, check=False)
                self.assertNotEqual(rejected.returncode, 0)
                self.assertIn("compiled artifacts differ from cold build transaction", rejected.stdout)
            finally:
                built.write_bytes(original)
            # A warm build must never be represented as a fresh transaction.
            qualify("warm-full", "full")
            warm_benchmark = json.loads((root / ".lake/warm-full/compiled-kernel-benchmark.json").read_text())
            self.assertIn("empty local Lake build directory", warm_benchmark["error"])
            self.assertFalse(warm_benchmark["acceptance_evidence"])

            # A new tracked source snapshot cannot borrow the old transaction,
            # even when its objects are still unchanged and kernel-checkable.
            write("Example/Other.lean", "theorem other_identity : 4 = 4 := rfl\n")
            commit()
            stale = run(sys.executable, "-c", """
import json
from pathlib import Path
from lean_verification.compiled import recheck
from lean_verification.input_manifest import InputManifest
root = Path.cwd()
manifest = InputManifest.capture(root)
p = json.loads((root / ".lake/full/compiled-kernel-benchmark.json").read_text())
recheck(root, root / ".lake/build/lib/lean", p["modules"], [], root,
        validate_inputs=manifest.validate_current,
        build_provenance=p["cold_build_transaction"], manifest=manifest)
""", env=installed_env, check=False)
            self.assertNotEqual(stale.returncode, 0)
            self.assertIn("verification inputs differ from cold build transaction", stale.stdout)

            # Unsafe declarations must fail the experimental coverage gate.
            write("Example/Other.lean", "unsafe def unchecked : Nat := 3\ntheorem other_identity : 3 = 3 := rfl\n")
            commit()
            run("lake", "--rehash", "build", "Example")
            code = """
from pathlib import Path
import subprocess
from lean_verification.compiled import recheck
from lean_verification.input_manifest import InputManifest
root = Path.cwd()
sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
manifest = InputManifest.capture(root)
recheck(root, root / ".lake/build/lib/lean",
        ["Example", "Example.Basic", "Example.Other"], [sysroot / "lib/lean"],
        sysroot, validate_inputs=manifest.validate_current)
"""
            rejected = run(sys.executable, "-c", code, env=installed_env, check=False)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("native kernel replay excludes declarations: unchecked", rejected.stdout)
            print("Compiled declaration coverage rejects unsafe exclusions", flush=True)
            write("Example/Other.lean", "theorem other_identity : 3 = 3 := rfl\n")

            def live(*args):
                return run(sys.executable, "-m", "lean_verification", "--root", str(root),
                           *args, env=installed_env).stdout
            live("watch", "--once")
            status = json.loads(live("status"))
            self.assertEqual(status["current_status"], "qualified")
            live("watch", "--once")
            self.assertEqual(json.loads(live("status"))["snapshot_commit"], status["snapshot_commit"])
            write("Example/Basic.lean", "def f (n : Nat) := n + 1\n")
            self.assertEqual(json.loads(live("status"))["current_status"], "pending")
            live("watch", "--once")
            self.assertEqual(json.loads(live("status"))["current_status"], "qualified")
            self.assertIn("n + 1", (root / "Example/Basic.lean").read_text())
            write("Example/Basic.lean", "axiom bad : False\ndef f (n : Nat) := 1 + n\n")
            commit()
            qualify("bad-axiom", check=False)
            write("Example/Basic.lean", "def f (n : Nat) := 1 + n\n")
            write("Outside.lean", "theorem hidden : True := trivial\n")
            commit()
            qualify("unregistered", check=False)


if __name__ == "__main__":
    unittest.main()
