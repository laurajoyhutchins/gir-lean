"""Scheduler tests: dependencies, bounded concurrency, and fail-closed behavior."""
import threading
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from girtools import replay as gir_replay
from lean_verification.replay import replay_graph, expand_local_graph, critical_path_weights, build_timings, pinned_search_path
from lean_verification.replay_cache import snapshot
from types import SimpleNamespace
import os
import subprocess
from unittest.mock import patch
from girtools.fixtures import select_fixtures


class ReplayTests(unittest.TestCase):
    def test_verification_entry_points_share_one_pipeline(self):
        import sys
        import verify
        for command, fresh, standalone in (
            ("incremental", False, False), ("replay", True, False),
            ("full", True, True)):
            with self.subTest(command=command), \
                 patch.object(sys, "argv", ["verify.py", command]), \
                 patch.object(verify.replay, "main") as run:
                verify.main()
                run.assert_called_once_with(fresh=fresh, standalone=standalone)

    def test_fresh_rejects_read_only_evidence(self):
        import sys
        from lean_verification import replay
        with patch.object(sys, "argv", ["verify.py", "--evidence-from", "other"]), \
             patch.object(replay.os, "chdir"):
            with self.assertRaises(SystemExit) as exc:
                replay.main(fresh=True, standalone=True)
            self.assertEqual(exc.exception.code, 2)

    def test_dependency_order_and_parallelism(self):
        graph = {"A": [], "B": [], "C": ["A", "B"], "D": ["C"]}
        finished = set()
        lock = threading.Lock()
        barrier = threading.Barrier(2)

        def check(name):
            with lock:
                self.assertTrue(set(graph[name]) <= finished)
            if name in {"A", "B"}:
                barrier.wait(timeout=5)
            with lock:
                finished.add(name)

        replay_graph(graph, check, 2)
        self.assertEqual(finished, set(graph))

    def test_failed_dependency_does_not_release_dependents(self):
        seen = []
        def check(name):
            seen.append(name)
            if name == "A":
                raise RuntimeError("simulated failure")
        with self.assertRaisesRegex(RuntimeError, "simulated failure"):
            replay_graph({"A": [], "B": ["A"]}, check, 2)
        self.assertEqual(seen, ["A"])

    def test_serial_fallback(self):
        seen = []
        replay_graph({"A": [], "B": ["A"], "C": ["B"]}, seen.append, 1)
        self.assertEqual(seen, ["A", "B", "C"])

    def test_cross_root_dependencies_replayed(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            sources = {}
            for name, body in {
                "GIR": "import Contract\n",
                "Contract": "import Compiler\nimport GIR.Core\n",
                "Compiler": "import Mathlib.Data.Nat.Basic\n",
                "GIR.Core": "",
                "Unused": "",
            }.items():
                path = root / (name + ".lean")
                path.write_text(body)
                sources[name] = (path, root, ())
            graph = expand_local_graph({"GIR": [], "GIR.Core": []}, sources)
            self.assertEqual(graph, {
                "GIR": ["Contract"], "GIR.Core": [],
                "Contract": ["Compiler", "GIR.Core"], "Compiler": [],
            })
            seen = []
            replay_graph(graph, seen.append, 1)
            self.assertLess(seen.index("Compiler"), seen.index("Contract"))
            self.assertLess(seen.index("Contract"), seen.index("GIR"))

    def test_critical_path_priority(self):
        graph = {"A": [], "B": [], "C": ["B"], "D": ["C"]}
        seen = []
        replay_graph(graph, seen.append, 1, {"A": 2, "B": 1, "C": 4, "D": 8})
        self.assertEqual(seen, ["B", "C", "D", "A"])
        self.assertEqual(critical_path_weights(graph)["B"], 3)

    def test_lake_timing_units(self):
        with TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            log.write_text("Built A (1m 22s)\nBuilt B (955ms)\nBuilt C (2.3s)\nReplayed D\n")
            self.assertEqual(build_timings(log), {"A": 82, "B": 0.955, "C": 2.3})
        self.assertEqual(build_timings(None), {})

    def test_lake_profile_uses_observed_work_and_path(self):
        from lean_verification.replay import lake_build_profile
        graph = {"A": [], "B": [], "C": ["A", "B"], "D": ["C"], "E": []}
        report = lake_build_profile(graph, {"A": 4, "B": 2, "D": 3,
                                            "External.X": 9}, 12, 4)
        self.assertEqual(report["observed_local_path"], ["A", "C", "D"])
        self.assertEqual(report["observed_local_path_seconds"], 7)
        self.assertEqual(report["observed_local_work_seconds"], 9)
        self.assertEqual(report["timed_local_modules"], 3)
        self.assertEqual(report["untimed_local_modules"], ["C", "E"])
        self.assertEqual(report["other_job_seconds"], {"External.X": 9})
        self.assertEqual(report["wall_seconds"], 12)

    def test_lake_profile_no_timed_jobs(self):
        from lean_verification.replay import lake_build_profile
        report = lake_build_profile({"A": []}, {}, 0.25, 1)
        self.assertEqual(report["observed_local_path"], [])
        self.assertEqual(report["untimed_local_modules"], ["A"])
        self.assertEqual(report["observed_local_path_seconds"], 0)

    def test_compilation_comparison_distinguishes_coverage_and_bytes(self):
        from lean_verification.replay import compare_compilation_outputs
        with TemporaryDirectory() as tmp:
            lake, replay = Path(tmp) / "lake", Path(tmp) / "replay"
            for root, items in (
                (lake, {"A.olean": b"a", "B.olean": b"old",
                        "C.olean": b"c", "C.ir": b"ir", "Extra.olean": b"x"}),
                (replay, {"A.olean": b"a", "B.olean": b"new",
                          "C.olean": b"c", "D.olean": b"d"}),
            ):
                root.mkdir()
                for name, data in items.items():
                    (root / name).write_bytes(data)
            modules = {name: SimpleNamespace(options=("-DwarningAsError=true",),
                                             imports=()) for name in "ABCD"}
            report = compare_compilation_outputs(lake, replay, modules,
                                                 {name: name for name in modules})
            self.assertEqual(report["counts"], {
                "identical-bytes": 1, "different-bytes": 1,
                "different-artifact-set": 1, "missing-primary": 1,
            })
            self.assertEqual(report["lake_only_primary_artifacts"], ["Extra.olean"])
            self.assertEqual(report["modules"]["A"]["replay_options"],
                             ["-DwarningAsError=true"])
            self.assertEqual(report["modules"]["B"]["status"], "different-bytes")
            self.assertEqual(report["modules"]["D"]["status"], "missing-primary")

    def test_compilation_transaction_requires_exact_setup_and_build_coverage(self):
        import json
        from lean_verification.compiled import capture_compilation
        from lean_verification.replay_cache import file_hash
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build = root / "build"
            objects = build / "lib/lean"
            objects.mkdir(parents=True)
            artifact = objects / "A.olean"
            artifact.write_bytes(b"synthetic object")
            log = root / "build.log"
            log.write_text("Built A (2ms)\n")
            setup = build / "A.setup.json"
            options = {"warningAsError": True}
            setup.write_text(json.dumps({"name": "A", "options": options}))
            manifest = SimpleNamespace(source_key="source", tool_key="tool",
                                       validate_current=lambda: None)
            modules = {"A": SimpleNamespace(options=("-DwarningAsError=true",))}
            result = capture_compilation(build, modules, manifest, log, build_timings(log))
            self.assertEqual(result["artifacts"], {"A.olean": file_hash(artifact)})
            self.assertEqual(result["setups"]["A"]["sha256"], file_hash(setup))
            with self.assertRaisesRegex(ValueError, "did not report compiling"):
                capture_compilation(build, modules, manifest, log, {})
            setup.write_text(json.dumps({"name": "A", "options": {}}))
            with self.assertRaisesRegex(ValueError, "actual Lake setup options differ"):
                capture_compilation(build, modules, manifest, log, build_timings(log))
            setup.unlink()
            with self.assertRaisesRegex(ValueError, "incomplete Lake module setup coverage"):
                capture_compilation(build, modules, manifest, log, build_timings(log))
            setup.write_text(json.dumps({"name": "A", "options": options}))
            (objects / "Extra.olean").write_bytes(b"unexpected")
            with self.assertRaisesRegex(ValueError, "compiled module inventory mismatch"):
                capture_compilation(build, modules, manifest, log, build_timings(log))

    def test_fixture_selection(self):
        self.assertEqual(len(select_fixtures()), 2)
        self.assertEqual(len(select_fixtures({"GIRTests"})), 2)
        self.assertEqual(select_fixtures({"GIRTests.Geographic"}), [("GIRTests.Geographic", "runChecks")])
        self.assertEqual(select_fixtures({"GIR.Algebra.Polynomial"}), [])

    def test_pinned_external_path_rejects_unregistered_directories(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            project = root / ".lake/build/lib/lean"
            package = root / ".lake/packages/mathlib/.lake/build/lib/lean"
            sysroot = root / "toolchain"
            path = os.pathsep.join(map(str, [project, package, sysroot / "lib/lean"]))
            paths, order = pinned_search_path(root, path, ["mathlib"], sysroot)
            self.assertEqual(order, ["package:mathlib", "lean-sysroot"])
            self.assertEqual(paths, [str(package), str(sysroot / "lib/lean")])
            with self.assertRaises(RuntimeError):
                pinned_search_path(root, path + os.pathsep + str(root / "untrusted"),
                                   ["mathlib"], sysroot)

    def test_external_identity_invalidates_only_external_consumers(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            subprocess.run(["git", "init", "-q", tmp], check=True)
            modules = {}
            for name, imports in (("A", ["Mathlib.X"]), ("B", ["A"]), ("C", ["Lean.Meta"])):
                path = root / (name + ".lean")
                path.write_text("".join("import " + dep + "\n" for dep in imports))
                modules[name] = SimpleNamespace(path=path, source_root=root,
                                                options=(), imports=imports)
            for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json",
                         ".gitignore", "lean-verification.json"):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("")
            subprocess.run(["git", "-C", tmp, "add", "."], check=True)
            project = SimpleNamespace(root=root)
            actual = subprocess.check_output
            with patch.dict(os.environ, {"GITHUB_ACTIONS": "false"}), \
                 patch("lean_verification.replay_cache.subprocess.check_output") as cmd:
                # Use real Git; the synthetic graph does not require Lean.
                def invoke(args, *a, **kw):
                    return "Lean test" if args[0] == "lean" else actual(args, *a, **kw)
                cmd.side_effect = invoke
                before = snapshot(project, modules, ["A", "B", "C"], {"Mathlib.X": "external-a"})
                after = snapshot(project, modules, ["A", "B", "C"], {"Mathlib.X": "external-b"})
                with self.assertRaises(KeyError):
                    snapshot(project, modules, ["A", "B", "C"], {})
            self.assertEqual({n for n in before if before[n] != after[n]}, {"A", "B"})

    def test_cycle_rejected(self):
        with self.assertRaises(ValueError):
            replay_graph({"A": ["B"], "B": ["A"]}, lambda _: None, 2)


if __name__ == "__main__":
    unittest.main()
