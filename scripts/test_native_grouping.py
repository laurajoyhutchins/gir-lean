"""Native mixed-request scoring regression; no mocked Lean replies."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest

from lean_verification.scoring_session import ScoringSession, evaluate_jobs, score_reply


class CountedSession(ScoringSession):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.starts = []

    def _start(self, module):
        self.starts.append(module)
        super()._start(module)


class NativeGrouping(unittest.TestCase):
    def test_mixed_native_requests(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            expression = "(n + 100) * (n + 200) + (n + 300) * (n + 400)"
            sources = {
                "Canonical": f"def canonical (n : Nat) : Nat := {expression}\n",
                "Bridge": "import Canonical\ndef bridge (n : Nat) : Nat := canonical n\n",
                "A": (f"import Canonical\ndef aliasA (n : Nat) : Nat := {expression}\n"
                      f"def left (n : Nat) : Nat := {expression} + 17\n"
                      f"def right (n : Nat) : Nat := {expression} + 23\n"),
                "B": (f"import Bridge\ndef aliasB (n : Nat) : Nat := {expression}\n"
                      f"def beta (n : Nat) : Nat := {expression} + 23\n"),
            }
            for module, source in sources.items():
                (root / (module + ".lean")).write_text(source, encoding="utf-8")
            env = dict(os.environ, LEAN_PATH=str(root))
            env.pop("LEAN_VERIFICATION_STRUCTURAL_DIR", None)
            for module in ("Canonical", "Bridge"):
                subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"],
                               cwd=root, env=env, check=True, capture_output=True, text=True)
            def plan(filename, members):
                path = root / filename
                path.write_text(json.dumps({"helper": "shared", "type": "Nat → Nat → Nat",
                                            "value": f"fun n k => {expression} + k",
                                            "members": [{"name": name, "parameters": ["n"],
                                                         "body": f"shared n {k}"} for name, k in members]}),
                                encoding="utf-8")
                return str(path)
            both = plan("both.json", [("left", 17), ("right", 23)])
            host = plan("host.json", [("left", 17)])
            member = plan("member.json", [("beta", 23)])
            requests = [
                [("A", ("--exact-preview", "A.lean", "aliasA", "canonical"))],
                [("B", ("--exact-preview", "B.lean", "aliasB", "canonical"))],
                [("A", ("--helper-preview", "A.lean", both))],
                [("A", ("--helper-part-preview", "A.lean", host, "host")),
                 ("B", ("--helper-part-preview", "B.lean", member, "member"))],
            ]
            start = time.perf_counter()
            with CountedSession(root, str(root)) as serial:
                expected = [[serial.request(module, *args) for module, args in parts] for parts in requests]
            serial_seconds = time.perf_counter() - start
            self.assertEqual(serial.starts, ["A", "B", "A", "B"])
            self.assertTrue(all(row["status"] in {"improving", "not-improving"}
                                for parts in expected for row in parts), expected)
            grouped = CountedSession(root, str(root))
            resumed = []
            def job(index, parts):
                replies = yield parts
                self.assertIsNone(grouped.process)
                resumed.append(index)
                return [score_reply(reply) for reply in replies]
            start = time.perf_counter()
            actual = evaluate_jobs(root, str(root), [job(i, parts) for i, parts in enumerate(requests)],
                                   session=grouped)
            grouped_seconds = time.perf_counter() - start
            self.assertEqual(grouped.starts, ["A", "B"])
            self.assertEqual(resumed, list(range(len(requests))))
            self.assertEqual(actual, expected)
            for module, source in sources.items():
                self.assertEqual((root / (module + ".lean")).read_text(), source)
            print(f"Native requests: 5; worker starts {len(serial.starts)} -> {len(grouped.starts)}; "
                  f"seconds {serial_seconds:.3f} -> {grouped_seconds:.3f}", flush=True)


if __name__ == "__main__":
    unittest.main()
