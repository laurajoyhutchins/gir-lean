"""Scheduler tests: dependencies, bounded concurrency, and fail-closed behavior."""
import threading
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from girtools.replay import replay_graph, expand_local_graph, critical_path_weights, build_timings
from girtools.fixtures import select_fixtures


class ReplayTests(unittest.TestCase):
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

    def test_fixture_selection(self):
        self.assertEqual(len(select_fixtures()), 2)
        self.assertEqual(len(select_fixtures({"GIRTests"})), 2)
        self.assertEqual(select_fixtures({"GIRTests.Geographic"}), [("GIRTests.Geographic", "runChecks")])
        self.assertEqual(select_fixtures({"GIR.Algebra.Polynomial"}), [])

    def test_cycle_rejected(self):
        with self.assertRaises(ValueError):
            replay_graph({"A": ["B"], "B": ["A"]}, lambda _: None, 2)


if __name__ == "__main__":
    unittest.main()
