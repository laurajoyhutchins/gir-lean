"""Regression of module-ordered scoring, reply binding and cleanup."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from lean_verification.scoring_session import evaluate_jobs, score_reply


class Worker:
    def __init__(self):
        self.calls = []
        self.starts = []
        self.module = None
        self.closed = False

    def request(self, module, name, path):
        assert Path(path).read_text() == name
        if self.module != module:
            self.starts.append(module)
        self.module = module
        self.calls.append((module, name))
        if name == "timeout":
            self.module = None
            raise subprocess.TimeoutExpired([name], 1)
        return {"module": module, "name": name}

    def close(self):
        self.closed = True
        self.module = None


class GroupedPreview(unittest.TestCase):
    def test_mixed_requests_and_report_order(self):
        worker = Worker()
        resumed, scratch_paths = [], []

        def job(name, parts):
            with tempfile.TemporaryDirectory() as tmp:
                scratch_paths.append(Path(tmp))
                requests = []
                for i, (module, value) in enumerate(parts):
                    path = Path(tmp) / str(i)
                    path.write_text(value)
                    requests.append((module, (value, str(path))))
                replies = yield requests
                self.assertTrue(worker.closed)
                self.assertTrue(Path(tmp).is_dir())
                resumed.append(name)
                return name, [score_reply(reply) for reply in replies]

        plans = [("alias-a", [("A", "exact-a")]),
                 ("alias-b", [("B", "exact-b")]),
                 ("helper-a", [("A", "helper-a")]),
                 ("helper-b", [("B", "helper-b")]),
                 ("bundle-1", [("A", "host-1"), ("C", "member-1")]),
                 ("bundle-2", [("B", "host-2"), ("C", "member-2")])]
        old = [module for _, parts in plans for module, _ in parts]
        old_starts = sum(i == 0 or module != old[i-1] for i, module in enumerate(old))
        rows = evaluate_jobs(".", "", [job(*plan) for plan in plans], session=worker)
        self.assertEqual(old_starts, 8)
        self.assertEqual(worker.starts, ["A", "B", "C"])
        self.assertEqual(worker.calls, sorted([part for _, parts in plans for part in parts], key=lambda p: p[0]))
        self.assertEqual(resumed, [name for name, _ in plans])
        self.assertEqual(rows, [(name, [{"module": m, "name": v} for m, v in parts]) for name, parts in plans])
        self.assertTrue(all(not p.exists() for p in scratch_paths))

    def test_failure_isolated_and_early_return(self):
        worker = Worker()
        with tempfile.TemporaryDirectory() as tmp:
            def job(module, name):
                path = Path(tmp) / name
                path.write_text(name)
                replies = yield [(module, (name, str(path)))]
                try:
                    return score_reply(replies[0])
                except subprocess.TimeoutExpired:
                    return {"status": "not-verified"}

            def early():
                if False:
                    yield []
                return {"status": "unsupported"}

            rows = evaluate_jobs(".", "", [job("A", "timeout"), early(), job("A", "valid")], session=worker)
            self.assertEqual(rows, [{"status": "not-verified"}, {"status": "unsupported"},
                                    {"module": "A", "name": "valid"}])
            self.assertEqual(worker.starts, ["A", "A"])
            self.assertTrue(worker.closed)

    def test_abort_closes_every_job(self):
        worker = Worker()
        paths = []

        def job():
            with tempfile.TemporaryDirectory() as tmp:
                paths.append(Path(tmp))
                yield []
                raise RuntimeError("unexpected candidate failure")

        with self.assertRaisesRegex(RuntimeError, "unexpected candidate failure"):
            evaluate_jobs(".", "", [job(), job()], session=worker)
        self.assertTrue(worker.closed)
        self.assertTrue(all(not p.exists() for p in paths))


if __name__ == "__main__":
    unittest.main()
