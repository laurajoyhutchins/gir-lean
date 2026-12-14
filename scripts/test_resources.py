"""Host-independent resource detection, advisory cost and admission tests."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import threading
import unittest
from unittest.mock import patch

from girtools.resources import (Cost, ResourcePlan, available_memory_mib,
                                bounded_memory, cpu_capacity, initial_worker_memory, memory_budget, read_costs, write_costs,
                                PUBLIC_RUNNER_MEMORY_MIB, effective_cpu_capacity,
                                lean_command, lake_command)
from girtools.replay import replay_graph


class ResourceTests(unittest.TestCase):
    def test_visible_cgroup_limits(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            proc, cg = root / "proc", root / "cg"
            (proc / "self").mkdir(parents=True)
            (cg / "parent/child").mkdir(parents=True)
            (proc / "self/cgroup").write_text("0::/parent/child\n")
            (proc / "meminfo").write_text("MemAvailable: 16777216 kB\n")
            (cg / "parent/cpu.max").write_text("250000 100000")
            (cg / "parent/memory.max").write_text(str(8 * 1024**3))
            (cg / "parent/memory.current").write_text(str(2 * 1024**3))
            (cg / "parent/child/memory.max").write_text("max")
            with patch("os.cpu_count", return_value=16), patch("os.sched_getaffinity", return_value=set(range(8)), create=True):
                self.assertEqual(cpu_capacity(proc, cg), 2)
            self.assertEqual(available_memory_mib(proc, cg), 6144)
            self.assertEqual(memory_budget(6144, 2048), 4096)
            self.assertEqual(memory_budget(None, 2048), 1)

    def test_public_memory_capacity(self):
        hosted = {"GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted"}
        self.assertEqual(PUBLIC_RUNNER_MEMORY_MIB, 16000000000 // (1024 * 1024))
        self.assertEqual(bounded_memory(32768, hosted), PUBLIC_RUNNER_MEMORY_MIB)
        self.assertEqual(bounded_memory(8192, hosted), 8192)
        self.assertIsNone(bounded_memory(None, hosted))
        self.assertEqual(bounded_memory(32768, {}), 32768)
        self.assertEqual(bounded_memory(32768, {**hosted, "RUNNER_ENVIRONMENT": "self-hosted"}), 32768)
        budget = memory_budget(bounded_memory(32768, hosted), 2048)
        self.assertEqual(budget, PUBLIC_RUNNER_MEMORY_MIB - 2048)
        share = initial_worker_memory(budget, 4)
        self.assertLessEqual(4 * share, budget)
        self.assertLess(budget - 4 * share, 4)
        self.assertEqual(initial_worker_memory(memory_budget(8192, 2048), 2), 3072)
        self.assertEqual(initial_worker_memory(memory_budget(None, 2048), 1), 1)
        self.assertEqual(initial_worker_memory(memory_budget(1024, 2048), 4), 1)
        with self.assertRaises(ValueError):
            initial_worker_memory(budget, 0)

    def test_hosted_thread_budget_and_lake_affinity(self):
        hosted = {"GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted"}
        self.assertEqual(effective_cpu_capacity(hosted, 32), 4)
        self.assertEqual(effective_cpu_capacity(hosted, 2), 2)
        self.assertEqual(effective_cpu_capacity({}, 32), 32)
        with patch("girtools.resources.effective_cpu_capacity", return_value=4):
            self.assertEqual(lean_command("A.lean", threads=1), ["lean", "-j1", "A.lean"])
            self.assertEqual(lean_command("A.lean", lake_env=True), ["lake", "env", "lean", "-j4", "A.lean"])
            for bad in (0, 5, True):
                with self.assertRaises(ValueError):
                    lean_command("A.lean", threads=bad)
            with self.assertRaises(ValueError):
                lean_command("-j8", "A.lean", threads=1)
            with patch.dict("os.environ", hosted), patch("girtools.resources.sys.platform", "linux"), \
                    patch("girtools.resources.shutil.which", return_value="/usr/bin/taskset"), \
                    patch("os.sched_getaffinity", return_value={2, 4, 6, 8, 10}, create=True):
                self.assertEqual(lake_command("build", "GIR"),
                                 ["/usr/bin/taskset", "-c", "2,4,6,8", "lake", "build", "GIR"])
        with patch.dict("os.environ", {"GITHUB_ACTIONS": "false"}):
            self.assertEqual(lake_command("build", "GIR"), ["lake", "build", "GIR"])

    def test_costs_are_advisory_and_round_trip(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "costs.json"
            self.assertEqual(read_costs(path, {"A"}), {})
            costs = {"A": Cost(2.5, 1000), "B": Cost(1, None)}
            write_costs(path, costs)
            self.assertEqual(read_costs(path, {"A"}), {"A": costs["A"]})
            bad = {"schema": 1, "modules": {"A": {"seconds": -1, "memory_mib": 1}}}
            path.write_text(json.dumps(bad))
            self.assertEqual(read_costs(path, {"A"}), {})

    def test_memory_admission_parallel_fit_and_oversized_fallback(self):
        graph = {"A": [], "B": [], "C": [], "D": ["A", "B", "C"]}
        plan = ResourcePlan(100, 80, {"A": Cost(3, 60), "B": Cost(2, 20),
                                     "C": Cost(1, 160), "D": Cost(1, 8)})
        lock = threading.Lock()
        barrier = threading.Barrier(2)
        seen = set()
        running = set()
        def check(name):
            with lock:
                self.assertTrue(set(graph[name]) <= seen)
                running.add(name)
                if name == "C":
                    self.assertEqual(running, {"C"})
            if name in {"A", "B"}:
                barrier.wait(timeout=5)
            with lock:
                running.remove(name)
                seen.add(name)
            return Cost(1, 8)
        replay_graph(graph, check, 4, {"A": 3, "B": 2, "C": 1, "D": 1},
                     resources=plan)
        self.assertEqual(seen, set(graph))
        self.assertEqual(plan.costs["A"], Cost(1, 8))

    def test_unknown_estimate_learns_and_cached_work_is_cheap(self):
        plan = ResourcePlan(100, 20, cached={"cached"})
        self.assertEqual(plan.estimate("new"), 20)
        plan.record("checked", Cost(2, 80))
        self.assertEqual(plan.estimate("new"), 100)
        self.assertEqual(plan.estimate("cached"), 1)


if __name__ == "__main__":
    unittest.main()
